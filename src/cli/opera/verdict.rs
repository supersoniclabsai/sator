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

fn valid_universal_count(o: &Options, count: usize) -> bool {
    if o.contracts.is_empty() {
        count == 0
    } else {
        (o.contracts.len()..256).contains(&count)
    }
}

// Reject an implementation passed as a specification before building the
// complete Lean model. Only Lean can accept a contract. In particular an
// empty file here is inconclusive because there may be several inputs.
fn reject_implementation(path: &str) -> Result<()> {
    use std::io::Read;
    let metadata = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    if !metadata.is_file() || metadata.len() > 131072 {
        return Err("expected a bounded regular .sator file".into());
    }
    let mut source = String::new();
    fs::File::open(path)
        .and_then(|f| f.take(131073).read_to_string(&mut source))
        .map_err(|e| e.to_string())?;
    if source.len() as u64 != metadata.len() {
        return Err("file changed during read".into());
    }
    let first = source
        .lines()
        .map(str::trim_start)
        .find(|line| !line.is_empty() && !line.starts_with('#'))
        .and_then(|line| line.split_ascii_whitespace().next());
    if matches!(first, Some("def" | "kernel")) {
        return Err(
            "--all-inputs requires matching laws in --contract, found an implementation".into(),
        );
    }
    Ok(())
}

fn law_count(n: usize) -> String {
    match n {
        0 => String::new(),
        1 => "1 law, ".into(),
        _ => format!("{n} laws, "),
    }
}

/// Joint reviews keep all bytes in one Lean process. Single-target reviews
/// pass matched snapshots through a private directory to the direct verifier.
fn unified(o: &Options, compiler: &str, wasm: &str, files: &[String]) -> Result<usize> {
    if o.all_inputs && o.all_targets.is_some() {
        for path in &files[1..] {
            reject_implementation(path)?;
        }
    }
    let reviewer = if o.all_targets.is_some() && !o.binary64 {
        Reviewer::with_model(
            tenet::portable_scalar_model(),
            include_str!("../../../verifier/PortableScalarMain.lean"),
        )?
    } else if o.all_targets.is_some() {
        Reviewer::with_model(
            tenet::portable_model(),
            include_str!("../../../verifier/PortableMain.lean"),
        )?
    } else {
        Reviewer::with_model(
            tenet::unified_model(),
            include_str!("../../../verifier/CompileMain.lean"),
        )?
    };
    let root = reviewer.stage.0.join("review");
    fs::create_dir(&root).map_err(|e| e.to_string())?;
    macro_rules! stage_sources {
        ($($name:literal),+ $(,)?) => {
            $(fs::write(root.join($name), include_bytes!(concat!("../../../opera/", $name)))
                .map_err(|e| e.to_string())?;)+
        };
    }
    stage_sources!(
        "compiler.sator",
        "wasm.sator",
        "scalar.sator",
        "float.sator",
        "driver.sator",
        "portable.sator",
        "text.sator",
        "linux.sator",
        "ptx.sator",
        "verilog.sator",
        "ptx64.sator",
        "elf64.sator",
        "rtl64.sator",
    );
    let seed = absolute(compiler)?;
    let module = absolute(wasm)?;
    if let Some([elf, ptx, verilog]) = &o.all_targets {
        let mut args = vec!["-M4096", "-DwarningAsError=true", "--run", "Main.lean"];
        if o.binary64 {
            stage_sources!("fpu64.v", "rtl64.v");
        } else {
            args.push(&reviewer.lean);
        }
        let targets = [absolute(elf)?, absolute(ptx)?, absolute(verilog)?];
        args.extend(["review", &files[0], &o.entry, &seed, &module]);
        args.extend(targets.iter().map(String::as_str));
        let laws = o.all_inputs && !o.contracts.is_empty();
        if laws {
            args.push("laws");
        }
        args.extend(files[1..].iter().map(String::as_str));
        let reference = o.reference.as_deref().map(absolute).transpose()?;
        let kind = if let Some(file) = reference.as_deref() {
            args.extend(["reference", file]);
            if laws {
                "binary64-reference-laws"
            } else {
                "binary64-reference"
            }
        } else if laws {
            "binary64-laws"
        } else if let Some(out) = &o.observed {
            args.extend(["observe", out]);
            args.extend(o.args.iter().map(String::as_str));
            "binary64"
        } else if o.all_inputs {
            "binary64-all-inputs"
        } else {
            "scalar"
        };
        let response = reviewer.invoke(&args)?.replace("\r\n", "\n");
        let prefix = format!("TENET_ACCEPT portable-{kind} ");
        let count = response
            .strip_prefix(&prefix)
            .and_then(|s| s.strip_suffix('\n'))
            .and_then(|s| s.parse::<usize>().ok())
            .ok_or("missing joint portable verdict")?;
        if response != format!("{prefix}{count}\n")
            || (o.all_inputs && !valid_universal_count(o, count))
            || (!o.contracts.is_empty() && count == 0)
        {
            return Err("invalid joint portable verdict".into());
        }
        return Ok(count);
    }
    let mode = if let Some((target, _)) = o.standalone {
        use crate::cli::Standalone;
        if o.binary64 && matches!(target, Standalone::Verilog) {
            stage_sources!("fpu64.v", "rtl64.v");
        }
        match target {
            _ if !o.binary64 => target.name(),
            Standalone::Elf => "elf64",
            Standalone::Verilog => "rtl64",
            Standalone::Ptx => "ptx64",
        }
    } else if o.kernel_wasm {
        "kernel"
    } else if o.binary64 {
        "binary64"
    } else {
        "linked"
    };
    let mut args = vec![
        "-M4096",
        "-DwarningAsError=true",
        "--run",
        "Main.lean",
        "review",
        mode,
        &files[0],
        &o.entry,
        "--review-unified",
        &seed,
        &module,
    ];
    let device;
    if let Some((_, file)) = &o.standalone {
        device = absolute(file)?;
        args.extend(["--device", &device]);
    }
    args.extend(files[1..].iter().map(String::as_str));
    let response = reviewer.invoke(&args)?.replace("\r\n", "\n");
    if response
        != format!(
            "OPERA_UNIFIED\nOPERA_REVIEWED {mode} {}\n",
            o.contracts.len()
        )
    {
        return Err("missing unified compiler verdict".into());
    }
    let path = |name: &str| absolute(root.join(name).to_str().ok_or("invalid review path")?);
    let mut direct = o.clone();
    direct.unified_wasm = None;
    direct.wasm_file = Some(path("application.wasm")?);
    let snapshots = (0..files.len())
        .map(|i| path(&format!("{i}.sator")))
        .collect::<Result<Vec<_>>>()?;
    let application = Reviewer::new(o.binary64, o.kernel_wasm)?;
    let mut web = None;
    if direct.standalone.is_some() && !o.binary64 {
        let target = direct.standalone.take();
        web = Some(application.verify("--direct-wasm", &direct, 1, &snapshots)?);
        direct.wasm_file = None;
        direct.standalone = target;
    }
    let dir = if let Some((target, file)) = &mut direct.standalone {
        *file = path("target.bin")?;
        format!("--direct-{}", target.name())
    } else {
        "--direct-wasm".to_owned()
    };
    let laws = application.verify(&dir, &direct, 1, &snapshots)?;
    if web.is_some_and(|count| count != laws) {
        return Err("Wasm and target law counts differ".into());
    }
    Ok(laws)
}

pub(in crate::cli) fn run(o: &Options) -> Result<String> {
    if o.no_opt() || o.verified || o.limit_set || o.output.is_some() || o.inputs.is_empty() {
        return Err(
            "expected tenet verify file.sator [--contract spec.sator] --evidence DIR".into(),
        );
    }
    if o.reference.is_some() && (!o.all_inputs || o.all_targets.is_none()) {
        return Err("--reference requires --all-inputs and --all-targets".into());
    }
    if o.all_targets.is_some()
        && (o.unified_wasm.is_none()
            || o.standalone.is_some()
            || o.kernel_wasm
            || (!o.binary64 && o.observed.is_some()))
    {
        return Err("--all-targets ELF PTX VERILOG requires a portable scalar or binary64 --unified-wasm request without a separate target".into());
    }
    if o.all_inputs
        && (!o.binary64
            || o.wasm_file.is_none()
            || o.evidence.is_some()
            || (!o.contracts.is_empty() && o.inputs.len() != 1)
            || o.observed.is_some()
            || !o.args.is_empty()
            || o.kernel_wasm
            || o.tensor_wasm)
    {
        return Err(
            "--all-inputs requires --binary64 and direct Wasm without observations. Exact contracts require one source"
                .into(),
        );
    }
    if o.unified_wasm.is_some()
        && (o.inputs.len() != 1
            || o.contracts.len() >= 64
            || o.compiler_wasm.is_some()
            || o.self_host
            || o.tensor_wasm
            || o.evidence.is_some()
            || o.wasm_file.is_none()
            || (!o.binary64 && !o.args.is_empty()))
    {
        return Err("--unified-wasm requires one source and direct application Wasm without another compiler".into());
    }
    if o.compiler_wasm.is_some() && (!o.kernel_wasm || o.self_host) {
        return Err("--compiler-wasm requires --kernel and excludes --self-host".into());
    }
    if o.kernel_replay.is_some() && (!o.kernel_wasm || o.self_host) {
        return Err("--replay INPUT OUTPUT requires --kernel and excludes --self-host".into());
    }
    if let Some((target, _)) = &o.standalone {
        if o.binary64 && (o.observed.is_some() || o.all_inputs) {
            if o.kernel_wasm || o.tensor_wasm || o.evidence.is_some() {
                return Err(
                    "binary64 device review expects only sources, contracts, observation and optional Wasm"
                        .into(),
                );
            }
        } else if (o.wasm_file.is_some() && o.unified_wasm.is_none())
            || o.binary64
            || o.kernel_wasm
            || o.tensor_wasm
            || o.evidence.is_some()
            || o.observed.is_some()
            || !o.args.is_empty()
        {
            return Err(format!(
                "--{} requires only scalar sources, contracts and an entry unless --binary64 and --result are both set",
                target.name()
            ));
        }
    }
    if o.self_host && (o.entry != "compile" || o.inputs.len() != 1) {
        return Err("--self-host requires one compiler source and the compile entry".into());
    }
    if o.tensor_wasm && o.kernel_wasm {
        return Err("--tensor cannot be combined with --kernel or --self-host".into());
    }
    if o.tensor_wasm {
        return review_tensor(o);
    }
    if o.kernel_wasm
        && (o.wasm_file.is_none()
            || o.evidence.is_some()
            || o.binary64
            || !o.contracts.is_empty()
            || o.observed.is_some()
            || !o.args.is_empty())
    {
        if o.self_host {
            return Err("--self-host requires only the compiler source and --wasm".into());
        }
        return Err("--kernel requires only sources, entry and --wasm".into());
    }
    if o.binary64 && o.observed.is_none() && !o.all_inputs {
        return Err(
            "binary64 verification requires --result VALUE and the original arguments".into(),
        );
    }
    let dir = match (o.evidence.as_deref(), &o.standalone) {
        (Some(path), _) => absolute(path)?,
        (None, Some((target, _))) => format!("--direct-{}", target.name()),
        (None, None) if o.wasm_file.is_some() && (o.binary64 || o.observed.is_none()) => {
            "--direct-wasm".into()
        }
        (None, None) => return Err("expected --evidence DIR".into()),
    };
    let files = o
        .inputs
        .iter()
        .chain(&o.contracts)
        .map(|p| absolute(p))
        .collect::<Result<Vec<_>>>()?;
    let (n, traced) = if let (Some(seed), Some(wasm)) = (&o.unified_wasm, &o.wasm_file) {
        (
            unified(o, seed, wasm, &files)?,
            "\nLean replay matched the unified compiler, stage transfers and application Wasm",
        )
    } else {
        (
            Reviewer::new(o.binary64, o.kernel_wasm)?.verify(&dir, o, o.inputs.len(), &files)?,
            "",
        )
    };
    if o.kernel_wasm {
        let compiled = if o.compiler_wasm.is_some() {
            "\nLean replay reproduced the compiler and this kernel Wasm"
        } else {
            ""
        };
        let replay = if o.kernel_replay.is_some() {
            "\nLean replay matched the return value and all mutable vectors"
        } else if o.self_host {
            "\nLean replay reproduced the compiler Wasm"
        } else {
            ""
        };
        return Ok(format!(
            "checked kernel {} ({n} functions, exact Wasm translation){compiled}{replay}{traced}",
            o.entry
        ));
    }
    if o.all_targets.is_some() {
        let scope = "portable OPERA, Wasm, modeled ELF, PTX lanes and Verilog ROM";
        return Ok(if o.all_inputs {
            let reference = if o.reference.is_some() {
                " against the reference"
            } else {
                ""
            };
            let laws = law_count(n);
            format!(
                "verified binary64 {}{reference} for all pairs of F64 input bits ({laws}{scope})",
                o.entry
            )
        } else if o.binary64 {
            format!(
                "checked binary64 {} for this invocation ({n} {}, {scope})",
                o.entry,
                if n == 1 { "contract" } else { "contracts" }
            )
        } else {
            format!(
                "verified scalar {} ({n} {}, {scope})",
                o.entry,
                if n == 1 { "law" } else { "laws" }
            )
        });
    }
    if o.all_inputs {
        let scope = match o.standalone {
            Some((crate::cli::Standalone::Ptx, _)) => "direct Wasm and modeled PTX batch lanes",
            Some((crate::cli::Standalone::Verilog, _)) => "direct Wasm and modeled Verilog ROM",
            Some((crate::cli::Standalone::Elf, _)) => "direct Wasm and modeled Linux x86-64 ELF",
            None => "direct Wasm",
        };
        let laws = law_count(n);
        return Ok(format!(
            "verified binary64 {} for all pairs of F64 input bits ({laws}{scope}){traced}",
            o.entry
        ));
    }
    if let Some((target, _)) = &o.standalone {
        if o.binary64 {
            return Ok(format!(
                "checked binary64 {} for this invocation ({n} {}, direct {}{}){traced}",
                o.entry,
                if n == 1 { "contract" } else { "contracts" },
                match target {
                    crate::cli::Standalone::Verilog => "Verilog",
                    crate::cli::Standalone::Ptx => "PTX",
                    crate::cli::Standalone::Elf => "Linux x86-64 ELF",
                },
                if o.wasm_file.is_some() {
                    " and Wasm"
                } else {
                    ""
                }
            ));
        }
        return Ok(format!(
            "verified scalar {} ({n} {}, {}){traced}",
            o.entry,
            if n == 1 { "law" } else { "laws" },
            target.description()
        ));
    }
    if o.evidence.is_none() && o.binary64 {
        return Ok(format!(
            "checked binary64 {} for this invocation ({n} {}, direct Wasm){traced}",
            o.entry,
            if n == 1 { "contract" } else { "contracts" }
        ));
    }
    if o.evidence.is_none() {
        return Ok(format!(
            "verified scalar {} ({n} {}, direct Wasm){traced}",
            o.entry,
            if n == 1 { "law" } else { "laws" }
        ));
    }
    if o.binary64 {
        return Ok(format!(
            "checked binary64 {} for this invocation ({n} {}, Rust source{})",
            o.entry,
            if n == 1 { "contract" } else { "contracts" },
            if o.wasm_file.is_some() {
                ", Wasm bytes"
            } else {
                ""
            }
        ));
    }
    Ok(format!(
        "verified scalar {} ({} {}, 9 artifacts){}{}",
        o.entry,
        n,
        if n == 1 { "law" } else { "laws" },
        if o.wasm_file.is_some() {
            ", external Wasm matched"
        } else {
            ""
        },
        o.observed
            .as_ref()
            .map(|v| format!(", result {v}"))
            .unwrap_or_default()
    ))
}

/// Pass original files straight to the standalone Lean reviewer. The
/// project resolver, Rust tensor parser and code generator are not used.
fn review_tensor(o: &Options) -> Result<String> {
    if o.binary64
        || o.evidence.is_some()
        || o.observed.is_some()
        || !o.contracts.is_empty()
        || !o.args.is_empty()
    {
        return Err(
            "tensor review expects only sources, --tensor, --wasm FILE and an optional --entry"
                .into(),
        );
    }
    let wasm = absolute(
        o.wasm_file
            .as_deref()
            .ok_or("tensor review requires --wasm FILE")?,
    )?;
    let sources = o
        .inputs
        .iter()
        .map(|s| absolute(s))
        .collect::<Result<Vec<_>>>()?;
    let mut args = vec![
        "-M4096",
        "-DwarningAsError=true",
        "--run",
        "Main.lean",
        &o.entry,
        &wasm,
    ];
    args.extend(sources.iter().map(String::as_str));
    let review = Reviewer::with_model(
        crate::tensor::tensor_model(),
        include_str!("../../../verifier/TensorMain.lean"),
    )?;
    let log = review.invoke(&args)?;
    let result = log.trim_end_matches(['\r', '\n']);
    let size = result
        .strip_prefix("TENET_ACCEPT tensor-wasm ")
        .and_then(|n| n.parse::<usize>().ok())
        .filter(|&n| n > 0 && n <= 8 * 1024 * 1024)
        .ok_or("missing independent tensor verdict")?;
    if result != format!("TENET_ACCEPT tensor-wasm {size}") {
        return Err("invalid independent tensor verdict".into());
    }
    Ok(format!(
        "verified tensor {} (direct Wasm, {size} bytes)",
        o.entry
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
    let (dir, files) = snapshot(&stage, sources, contracts)?;
    let specs: Vec<_> = contracts
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    evidence::bundle(&dir, sources, &specs, p, f, !o.no_opt(), Some(outputs))?;
    let path = absolute(dir.to_str().ok_or("invalid evidence path")?)?;
    let n = Reviewer::new(false, false)?.verify(&path, o, sources.len(), &files)?;
    if n == 0 || n != p.laws.len() {
        return Err("verified build requires matching scalar laws".into());
    }
    Ok(())
}

fn snapshot(
    stage: &Stage,
    sources: &[(&str, &str)],
    contracts: &[(String, String)],
) -> Result<(std::path::PathBuf, Vec<String>)> {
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
    Ok((root.join("evidence"), files))
}

pub(in crate::cli) fn run_float(
    o: &Options,
    sources: &[(&str, &str)],
    contracts: &[(String, String)],
    m: &crate::kernel::Module,
) -> Result<String> {
    let stage = Stage::new()?;
    let (dir, files) = snapshot(&stage, sources, contracts)?;
    let specs: Vec<_> = contracts
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let rust = evidence::float_bundle(&dir, sources, &specs, m, &o.entry)?;
    let path = absolute(dir.to_str().ok_or("invalid binary64 evidence path")?)?;
    // Check the exact translation and bounded evaluation before launching rustc.
    let review = Reviewer::new(true, false)?;
    review.verify(&path, o, sources.len(), &files)?;
    let value = super::standalone(o, &rust, false)?;
    let mut observed = o.clone();
    observed.observed = Some(value.clone());
    review.verify(&path, &observed, sources.len(), &files)?;
    Ok(value)
}

/// One isolated model per review, shared by preflight and the observation.
struct Reviewer {
    stage: Stage,
    lean: String,
}

impl Reviewer {
    fn invoke(&self, args: &[&str]) -> Result<String> {
        let out = Command::new(&self.lean)
            .current_dir(&self.stage.0)
            .env("LEAN_PATH", &self.stage.0)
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
    }

    fn new(binary64: bool, kernel: bool) -> Result<Self> {
        let (model, driver) = if kernel {
            (
                tenet::kernel_wasm_model(),
                include_str!("../../../verifier/KernelMain.lean"),
            )
        } else if binary64 {
            (
                tenet::float_model(),
                include_str!("../../../verifier/FloatMain.lean"),
            )
        } else {
            (
                tenet::verdict_model(),
                include_str!("../../../verifier/Main.lean"),
            )
        };
        Self::with_model(model, driver)
    }

    fn with_model(model: String, driver: &str) -> Result<Self> {
        let lean = env::var("SATOR_LEAN").unwrap_or_else(|_| "lean".into());
        let lean = if Path::new(&lean).components().count() > 1 {
            absolute(&lean)?
        } else {
            lean
        };
        let stage = Stage::new()?;
        let checker = Self { stage, lean };
        if !checker
            .invoke(&["--version"])?
            .starts_with("Lean (version 4.36.0,")
        {
            return Err("verification requires Lean 4.36.0".into());
        }
        fs::write(checker.stage.0.join("Verdict.lean"), model)
            .and_then(|()| fs::write(checker.stage.0.join("Main.lean"), driver))
            .map_err(|e| e.to_string())?;
        if !checker
            .invoke(&[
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
        Ok(checker)
    }

    fn verify(&self, dir: &str, o: &Options, inputs: usize, files: &[String]) -> Result<usize> {
        if o.binary64 && dir == "--direct-verilog" {
            fs::write(
                self.stage.0.join("hardware.v"),
                concat!(
                    include_str!("../../../opera/fpu64.v"),
                    include_str!("../../../opera/rtl64.v")
                ),
            )
            .map_err(|e| e.to_string())?;
        } else if o.binary64 && !matches!(dir, "--direct-wasm" | "--direct-ptx" | "--direct-elf") {
            fs::write(
                self.stage.0.join("rotas.rs"),
                include_str!("../../kernel/rotas.rs"),
            )
            .map_err(|e| e.to_string())?;
        }
        let count = inputs.to_string();
        let mut args = vec![
            "-M4096",
            "-DwarningAsError=true",
            "--run",
            "Main.lean",
            &self.lean,
            dir,
            &o.entry,
            &count,
        ];
        let wasm = o.wasm_file.as_deref().map(absolute).transpose()?;
        if let Some(wasm) = &wasm {
            args.extend(["wasm", wasm.as_str()]);
        }
        let standalone;
        if let Some((target, file)) = &o.standalone {
            standalone = absolute(file)?;
            args.extend([target.name(), standalone.as_str()]);
        }
        let seed;
        if let Some(path) = &o.compiler_wasm {
            fs::write(
                self.stage.0.join("compiler.sator"),
                include_bytes!("../../../opera/compiler.sator"),
            )
            .map_err(|e| e.to_string())?;
            seed = absolute(path)?;
            args.extend(["compiler", seed.as_str()]);
        }
        let frames;
        if let Some((input, output)) = &o.kernel_replay {
            frames = (absolute(input)?, absolute(output)?);
            args.extend(["replay", frames.0.as_str(), frames.1.as_str()]);
        }
        args.extend(files.iter().map(String::as_str));
        let kind = if o.all_inputs {
            args.push("all-inputs");
            match dir {
                "--direct-wasm" => "binary64-all-inputs",
                "--direct-ptx" => "binary64-all-inputs-ptx",
                "--direct-elf" => "binary64-all-inputs-elf",
                "--direct-verilog" => "binary64-all-inputs-verilog",
                _ => return Err("unsupported universal binary64 target".into()),
            }
        } else if o.compiler_wasm.is_some() {
            if o.kernel_replay.is_some() {
                "kernel-replay-compiled"
            } else {
                "kernel-wasm-compiled"
            }
        } else if o.kernel_replay.is_some() {
            "kernel-replay"
        } else if o.self_host {
            args.push("self-host");
            "self-host"
        } else if o.kernel_wasm {
            "kernel-wasm"
        } else if let Some(answer) = &o.observed {
            args.extend(["observe", answer.as_str()]);
            args.extend(o.args.iter().map(String::as_str));
            match (o.binary64, wasm.is_some()) {
                (true, _) if dir == "--direct-verilog" => "direct-binary64-verilog",
                (true, _) if dir == "--direct-elf" => "direct-binary64-elf",
                (true, _) if dir == "--direct-ptx" => "direct-binary64-ptx",
                (true, true) if dir == "--direct-wasm" => "direct-binary64-wasm",
                (true, true) => "binary64-wasm",
                (true, false) => "binary64",
                (false, true) => "observation-wasm",
                (false, false) => "observation",
            }
        } else if o.binary64 {
            args.push("predict");
            args.extend(o.args.iter().map(String::as_str));
            "prediction"
        } else if let Some(kind) = dir.strip_prefix("--") {
            match kind {
                "direct-elf" | "direct-ptx" | "direct-verilog" | "direct-wasm" => kind,
                _ => return Err("unknown standalone target".into()),
            }
        } else if wasm.is_some() {
            "scalar-wasm"
        } else {
            "scalar"
        };
        let log = self.invoke(&args)?;
        let result = log.trim_end_matches(['\r', '\n']);
        let n = result
            .strip_prefix(&format!("TENET_ACCEPT {kind} "))
            .and_then(|s| s.parse::<usize>().ok())
            .ok_or("missing independent verdict")?;
        if result != format!("TENET_ACCEPT {kind} {n}")
            || (files.len() > inputs && n == 0)
            || (o.all_inputs && !valid_universal_count(o, n))
        {
            return Err("invalid independent verdict".into());
        }
        Ok(n)
    }
}

#[cfg(test)]
mod tests;
