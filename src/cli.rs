mod arepo;
mod evidence;
mod opera;
use crate::{
    assembly, dynamic, emit, ffi, hir, kernel, mir, native, physics, service, tenet, tensor,
};
use std::env;
use std::fs::File;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::ExitCode;

const HELP: &str = "\
SATOR
  sator new NAME [--lib]
  sator init [directory] [--name NAME] [--lib]
  sator check [file.sator | directory]
  sator test [file.sator | directory] [--list] [--filter TEXT] [--fail-fast]
  sator build [file.sator | directory]
  sator run [file.sator | directory] [--verified] [-- values...]
  sator run kernel.sator --check-f64 [--contract spec.sator] [-- values...]
  sator publish --github OWNER/REPO [--project DIR] [--dry-run] [--index DIR]
  sator add NAME@VERSION --index DIR
  sator add PATH | add --github OWNER/REPO@TAG | remove NAME | tree | list | metadata | clean
  sator install [--path DIR] [--root DIR] | uninstall NAME

Use sator.sator for project settings or start with a single main.sator.
Build products go under build/. Use require \"math\" for local modules.
Use opera to compile, tenet to verify proofs and arepo to manage packages.
Use sator help packages, sator help test or sator help tools for details.";

const TOOLS: &str = "\
SATOR tools
  sator check file.sator ...
  sator prove file.sator ... [--contract reviewed.sator]
  sator antt file.sator ... [--contract reviewed.sator] [-o checked.antt]
  sator fpga file.sator ... [--entry name] [-o ice40.v]
  sator equiv file.sator ... [--entry name] [-o checked.lean]
  sator certificate file.sator ... [--entry name] [-o proof.lean]
  sator serve file.sator ... [--bind 127.0.0.1:8080] [--workers 4]
  sator lib file.sator ... [--target os-arch] [--link object] -o file.so|file.dll|file.dylib
  sator obj file.sator ... [--target os-arch] [--entry name] [--verified] -o file.o|file.obj
  sator build foreign.sator ... --link file.o [--entry name] -o program
  sator c|header|rust file.sator ... [-o file]
  sator tensor file.sator --entry name -- row-major-values ...
  sator build tensor.sator [--target host|cuda|wasm] [--entry name] [--verified] [-o file]
  sator cuda file.sator --entry name [-o file.cu]
  sator lean file.sator ... [--contract reviewed.sator]
  sator run file.sator ... [--entry name] [--stats] [--no-opt] [-- values...]
  sator run checked.sator [--no-opt] -- --raw
  sator net file.sator ... [--entry name] [--no-opt]
  sator asm file.sator ... [-o module.sasm]
  sator link file.sasm ... [-o linked.sasm]
  sator reduce file.sasm ... [--entry name] [--steps N] [--nodes N] [--stats] [-- values...]
  sator run recursive.sator ... [--steps N] [--nodes N] [--stats] [-- values...]
  tenet prove recursive.sator|recursive.sasm [--entry name]
  sator build recursive.sator --verified [--target cuda] -o program
  sator build recursive.sator|recursive.sasm|kernel.sator [--entry name] -o program
  sator build kernel.sator|recursive.sator|recursive.sasm --target cuda [--entry name] -o program
  sator ptx|cubin|sass recursive.sator [--entry name] [--steps N] [--nodes N] -o file
  sator build|obj|lib|header|rust scalar.sator --target cuda [--entry name] -o file
  sator cuda kernel.sator [--entry name] [-o program.cu]
  sator build file.sator ... [--target linux-x64|windows-x64|wasm] [--entry name] [--verified] -o program
  sator verilog|ptx file.sator ... [--entry name] [-o file]
  sator x86 file.sator ... [--entry name] -o body.bin
  sator build file.sator --target macos-arm64|swift|c [-O0|-O1|-O2|-O3] -o file
  sator --version

-O1 is the default. --no-opt selects -O0. The last optimization flag wins.
check validates syntax and types. run evaluates the selected net (default main).
equiv checks the scalar backend certificate in Lean. certificate only emits it.
--verified on scalar build or obj checks source, laws and emitted bytes in Lean.
--verified on parallel nets checks the fork schedule for every reachable definition.
Integer arguments are unsigned decimal words. Boolean arguments are 0 or 1.
Tensor inputs use one comma-separated list per argument or --raw on built programs.
Tensor verification checks the plan and portable Wasm bytes. Native code is outside the proof.
Output files must be new. Use --contract file.sator for independent proof obligations.";

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy)]
enum Standalone {
    Elf,
    Verilog,
    Ptx,
}

impl Standalone {
    fn name(self) -> &'static str {
        match self {
            Self::Elf => "elf",
            Self::Verilog => "verilog",
            Self::Ptx => "ptx",
        }
    }

    fn description(self) -> &'static str {
        match self {
            Self::Elf => "Linux x86-64 ELF",
            Self::Verilog => "combinational Verilog",
            Self::Ptx => "PTX batch kernel",
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
enum Optimization {
    O0,
    #[default]
    O1,
    O2,
    O3,
}

impl Optimization {
    fn parse(value: &str) -> Result<Self> {
        match value {
            "0" | "false" => Ok(Self::O0),
            "1" | "true" => Ok(Self::O1),
            "2" => Ok(Self::O2),
            "3" => Ok(Self::O3),
            _ => Err("expected optimization level 0, 1, 2 or 3".into()),
        }
    }

    fn flag(self) -> &'static str {
        ["-O0", "-O1", "-O2", "-O3"][self as usize]
    }
}

#[derive(Clone, Default)]
struct Options {
    command: String,
    inputs: Vec<String>,
    links: Vec<String>,
    contracts: Vec<String>,
    output: Option<String>,
    evidence: Option<String>,
    observed: Option<String>,
    binary64: bool,
    all_inputs: bool,
    reference: Option<String>,
    all_targets: Option<[String; 3]>,
    kernel_wasm: bool,
    compiler_wasm: Option<String>,
    unified_wasm: Option<String>,
    kernel_replay: Option<(String, String)>,
    word_output: bool,
    self_host: bool,
    tensor_wasm: bool,
    wasm_file: Option<String>,
    standalone: Option<(Standalone, String)>,
    target: Option<String>,
    gpu: Option<u8>,
    bind: Option<String>,
    workers: Option<usize>,
    limits: dynamic::Limits,
    limit_set: bool,
    verified: bool,
    explicit_entry: bool,
    entry: String,
    args: Vec<String>,
    optimization: Option<Optimization>,
    bootstrap_source: bool,
    stats: bool,
    tests: Option<arepo::Selection>,
}

impl Options {
    fn level(&self) -> Optimization {
        self.optimization.unwrap_or_default()
    }

    fn no_opt(&self) -> bool {
        self.level() == Optimization::O0
    }

    fn check_level(&self, certificate: bool) -> Result<()> {
        if self.level() > Optimization::O1
            && (certificate
                || self.verified
                || self.binary64
                || !self.contracts.is_empty()
                || matches!(
                    self.command.as_str(),
                    "verify" | "evidence" | "certificate" | "prove" | "equiv" | "fpga" | "lean"
                ))
        {
            return Err("checked translations support only -O0 and -O1".into());
        }
        Ok(())
    }

    fn new(command: &str) -> Self {
        Self {
            command: command.into(),
            entry: "main".into(),
            ..Self::default()
        }
    }

    fn parse(command: &str, mut it: impl Iterator<Item = String>) -> Result<Self> {
        let mut options = Self::new(command);
        if command == "test" {
            options.tests = Some(arepo::Selection::default());
        }
        while let Some(arg) = it.next() {
            match arg.as_str() {
                "--list" | "--fail-fast" | "--filter" | "--json" if command == "test" => {
                    let tests = options.tests.as_mut().ok_or("missing test selection")?;
                    match arg.as_str() {
                        "--list" if !tests.list => tests.list = true,
                        "--json" if !tests.json => tests.json = true,
                        "--fail-fast" if !tests.fail_fast => tests.fail_fast = true,
                        "--filter" if tests.filter.is_none() => {
                            tests.filter = Some(
                                it.next()
                                    .filter(|v| !v.is_empty() && !v.starts_with('-'))
                                    .ok_or("missing test filter")?,
                            );
                        }
                        _ => return Err(format!("duplicate option {arg}")),
                    }
                }
                "--contract" => options
                    .contracts
                    .push(it.next().ok_or("missing contract file")?),
                "--binary64" if matches!(options.command.as_str(), "evidence" | "verify") => {
                    options.binary64 = true
                }
                "--all-inputs" if options.command == "verify" && !options.all_inputs => {
                    options.all_inputs = true
                }
                "--reference" if options.command == "verify" && options.reference.is_none() => {
                    options.reference = Some(it.next().ok_or("missing reference kernel")?);
                }
                "--all-targets" if options.command == "verify" && options.all_targets.is_none() => {
                    options.all_targets = Some([
                        it.next().ok_or("missing ELF file")?,
                        it.next().ok_or("missing PTX file")?,
                        it.next().ok_or("missing Verilog file")?,
                    ]);
                }
                "--self-host" if options.command == "verify" => {
                    options.self_host = true;
                }
                "--kernel" if options.command == "verify" && !options.kernel_wasm => {
                    options.kernel_wasm = true
                }
                "--unified-wasm"
                    if options.command == "verify" && options.unified_wasm.is_none() =>
                {
                    options.unified_wasm = Some(it.next().ok_or("missing unified Wasm file")?);
                }
                "--compiler-wasm"
                    if options.command == "verify" && options.compiler_wasm.is_none() =>
                {
                    options.compiler_wasm = Some(it.next().ok_or("missing compiler Wasm file")?);
                }
                "--replay" if options.command == "verify" && options.kernel_replay.is_none() => {
                    let input = it.next().ok_or("missing kernel replay input")?;
                    let output = it.next().ok_or("missing kernel replay output")?;
                    options.kernel_replay = Some((input, output));
                }
                "--tensor" if options.command == "verify" && !options.tensor_wasm => {
                    options.tensor_wasm = true
                }
                "--elf" | "--verilog" | "--ptx" if options.command == "verify" => {
                    if options.standalone.is_some() {
                        return Err("expected one standalone artifact".into());
                    }
                    let target = match arg.as_str() {
                        "--elf" => Standalone::Elf,
                        "--verilog" => Standalone::Verilog,
                        _ => Standalone::Ptx,
                    };
                    let path = it
                        .next()
                        .ok_or_else(|| format!("missing {} file", target.description()))?;
                    options.standalone = Some((target, path));
                }
                "--wasm" if options.command == "verify" && options.wasm_file.is_none() => {
                    options.wasm_file = Some(it.next().ok_or("missing Wasm file")?);
                }
                "--check-f64" if options.command == "run" => options.binary64 = true,
                "--result" if options.command == "verify" && options.observed.is_none() => {
                    options.observed = Some(it.next().ok_or("missing observed result")?)
                }
                "--evidence" if options.command == "verify" && options.evidence.is_none() => {
                    options.evidence = Some(it.next().ok_or("missing evidence directory")?)
                }
                "-o" => options.output = Some(it.next().ok_or("missing output file")?),
                "--target" => options.target = Some(it.next().ok_or("missing target")?),
                "--bind" => options.bind = Some(it.next().ok_or("missing address")?),
                "--link" => options.links.push(it.next().ok_or("missing object file")?),
                "--steps" => {
                    options.limit_set = true;
                    options.limits.steps = it
                        .next()
                        .ok_or("missing steps")?
                        .parse()
                        .map_err(|_| "invalid step bound")?
                }
                "--nodes" => {
                    options.limit_set = true;
                    options.limits.nodes = it
                        .next()
                        .ok_or("missing nodes")?
                        .parse()
                        .map_err(|_| "invalid node bound")?
                }
                "--workers" => {
                    options.workers = Some(
                        it.next()
                            .ok_or("missing workers")?
                            .parse()
                            .map_err(|_| "invalid worker count")?,
                    )
                }
                "--verified" => options.verified = true,
                "--entry" if command != "test" => {
                    options.entry = it.next().ok_or("missing entry name")?;
                    options.explicit_entry = true;
                }
                "--stats" => options.stats = true,
                "--no-opt" => options.optimization = Some(Optimization::O0),
                "-O0" | "-O1" | "-O2" | "-O3" => {
                    options.optimization = Some(Optimization::parse(&arg[2..])?)
                }
                "--source" if command == "bootstrap" => options.bootstrap_source = true,
                "--native" if command == "bootstrap" => options.target = Some("linux-x64".into()),
                "--" if command != "test" => {
                    options.args.extend(it);
                    break;
                }
                flag if flag.starts_with('-') => return Err(format!("unknown option {flag}")),
                _ => options.inputs.push(arg),
            }
        }
        // Resolve the implied kernel mode after parsing either flag order.
        options.kernel_wasm |= options.self_host;
        if options.self_host && !options.explicit_entry {
            options.entry = "compile".into();
        }
        if options.entry.starts_with('$') {
            return Err("a private symbol cannot be the entry point".into());
        }
        if (options.bind.is_some() || options.workers.is_some())
            && !matches!(options.command.as_str(), "serve" | "build")
        {
            return Err("--bind and --workers require serve or build".into());
        }
        if !matches!(options.command.as_str(), "run" | "tensor" | "reduce")
            && (options.stats || (!options.args.is_empty() && options.observed.is_none()))
        {
            return Err("unexpected program arguments or --stats".into());
        }
        if !options.links.is_empty() && !matches!(options.command.as_str(), "lib" | "build") {
            return Err("--link requires lib or build".into());
        }
        let gpu_binding = matches!(options.command.as_str(), "header" | "rust")
            && options.target.as_deref() == Some("cuda");
        if options.target.is_some()
            && !gpu_binding
            && !matches!(
                options.command.as_str(),
                "lib" | "obj" | "build" | "bootstrap"
            )
        {
            return Err("--target requires lib, obj, build, bootstrap or a CUDA binding".into());
        }
        if options.output.is_some()
            && matches!(
                options.command.as_str(),
                "check" | "test" | "prove" | "run" | "serve" | "reduce" | "tensor"
            )
        {
            return Err("unexpected output path".into());
        }
        options.check_level(false)?;
        Ok(options)
    }

    fn words(&self) -> Result<Vec<u32>> {
        self.args
            .iter()
            .map(|s| s.parse().map_err(|_| format!("invalid U32 argument {s}")))
            .collect()
    }
}

fn load(inputs: &[String], ext: &str) -> Result<Vec<(String, String)>> {
    if inputs.is_empty() {
        return Err("expected a source file".into());
    }
    let mut budget = 16 * 1024 * 1024u64;
    let mut files = Vec::new();
    for name in inputs {
        if Path::new(name).extension().and_then(|x| x.to_str()) != Some(ext) {
            return Err(format!("expected .{ext} file, got {name}"));
        }
        let mut text = String::new();
        File::open(name)
            .and_then(|f| f.take(budget + 1).read_to_string(&mut text))
            .map_err(|e| format!("{name} ({e})"))?;
        budget = budget
            .checked_sub(text.len() as u64)
            .ok_or("input exceeds 16 MiB")?;
        files.push((name.clone(), text));
    }
    Ok(files)
}

fn write_file(path: &str, data: &[u8], executable: bool) -> Result<String> {
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    if executable {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o755);
    }
    #[cfg(not(unix))]
    let _ = executable;
    opts.open(path)
        .and_then(|mut f| f.write_all(data))
        .map_err(|e| format!("{path} ({e})"))?;
    Ok(format!("wrote {path}"))
}

fn output(o: &Options, text: String) -> Result<String> {
    match &o.output {
        Some(path) => write_file(path, text.as_bytes(), false),
        None => Ok(text),
    }
}

fn tensor_command(o: &Options, sources: &[(&str, &str)], session: &mut Session) -> Result<String> {
    if !o.contracts.is_empty() {
        return Err("tensor methods do not support scalar proof contracts".into());
    }
    let m = tensor::parse(sources)?;
    if o.command == "check" && !o.verified {
        return Ok(format!("checked {} tensor methods", m.functions().len()));
    }
    let f = if !o.explicit_entry && m.functions().len() == 1 {
        &m.functions()[0]
    } else {
        m.function(&o.entry)?
    };
    let wasm = o.command == "build" && o.target.as_deref() == Some("wasm");
    let prove = o.verified
        || session.certify_build
        || session.tensor_proof
        || matches!(o.command.as_str(), "prove" | "equiv");
    if o.no_opt() && (wasm || prove || matches!(o.command.as_str(), "lean" | "certificate")) {
        return Err("portable tensor verification and Wasm require the optimized schedule".into());
    }
    if prove && session.tensor.is_none() {
        let review = f.review(sources)?;
        review.proof.verify()?;
        session.tensor = Some(review);
    }
    match o.command.as_str() {
        "prove" | "check" | "equiv" if o.output.is_none() => {
            return Ok(format!("Lean verified the tensor plan, conditional output agreement and Wasm bytes for {}", f.name()))
        }
        "lean" | "certificate" | "equiv" => {
            let review = match &session.tensor {
                Some(review) => review,
                None => &f.review(sources)?,
            };
            return output(o, review.proof.script().to_owned());
        }
        "c" => return output(o, f.emit_c()?),
        "build" if wasm => {
            let out = o.output.as_deref().ok_or("Wasm build needs an output path")?;
            return match &session.tensor {
                Some(review) => write_file(out, &review.wasm, false),
                None => write_file(out, &f.emit_wasm()?, false),
            };
        }
        "build" if o.target.as_deref() == Some("cuda") => {
            if o.no_opt() {
                return Err("CUDA does not support --no-opt".into());
            }
            let image = session.assemble(o, f.emit_ptx()?)?;
            return opera::gpu_artifact(o, &f.emit_gpu_program(image)?);
        }
        "build" | "rust" => return opera::standalone(o, &f.emit_rust()?, false),
        "lib" | "obj" if opera::target(o) == "cuda" => {
            let image = session.assemble(o, f.emit_ptx()?)?;
            return opera::gpu_artifact(o, &f.emit_driver(image)?);
        }
        "lib" | "obj" => return opera::artifact(o, &f.emit_c()?),
        "cuda" => return output(o, f.emit_cuda()?),
        "ptx" | "cubin" | "sass" => return session.gpu_output(o, f.emit_ptx()?),
        "run" | "tensor" => {}
        _ => {
            return Err(
                "tensor modules support check, run, tensor, build, prove, lean, certificate, equiv, rust, c, cuda, ptx, cubin, sass, obj and lib"
                    .into(),
            )
        }
    }
    if o.args.len() != f.inputs().len() {
        return Err(format!(
            "{} expects {} matrices",
            f.name(),
            f.inputs().len()
        ));
    }
    match f.output().element {
        tensor::Element::F32 => tensor_values(o, f, |data| f.run(data)),
        tensor::Element::F64 => tensor_values(o, f, |data| f.run64(data)),
    }
}

fn tensor_values<T: std::str::FromStr + std::fmt::Display>(
    o: &Options,
    f: &tensor::Function,
    run: impl FnOnce(&[&[T]]) -> Result<Vec<T>>,
) -> Result<String> {
    let mut data = Vec::new();
    for (xs, (name, shape)) in o.args.iter().zip(f.inputs()) {
        let row = xs
            .split(',')
            .map(|x| {
                x.trim()
                    .parse::<T>()
                    .map_err(|_| format!("invalid {:?} in {name}", shape.element))
            })
            .collect::<Result<Vec<_>>>()?;
        if row.len() != shape.len() {
            return Err(format!("{name} needs {shape}, got {} elements", row.len()));
        }
        data.push(row);
    }
    let parts = data.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let result = run(&parts)?;
    if o.stats {
        eprintln!(
            "output {}, {} kernels, {} scratch floats",
            f.output(),
            f.kernel_count(),
            f.workspace_len()
        );
    }
    let mut text = String::new();
    for (i, v) in result.iter().enumerate() {
        if i != 0 {
            text.push(if i % f.output().cols == 0 { '\n' } else { ',' });
        }
        text.push_str(&v.to_string());
    }
    Ok(text)
}

fn net_command(
    o: &Options,
    sources: &[(&str, &str)],
    is_asm: bool,
    session: &mut Session,
) -> Result<String> {
    if !o.contracts.is_empty() {
        return Err("dynamic nets do not support scalar proof contracts".into());
    }
    if o.entry.starts_with("__st_") {
        return Err("private net cannot be the entry point".into());
    }
    let assembly = matches!(o.command.as_str(), "asm" | "net") && !is_asm;
    if assembly && !o.verified {
        return output(o, hir::net::assembly(sources)?);
    }
    let m = if is_asm {
        dynamic::parse(sources)?
    } else {
        hir::net::parse(sources)?
    };
    // Explicit budgets and diagnostics use the observable FIFO schedule.
    let auto = !o.no_opt() && !o.limit_set && !o.stats;
    if o.command == "lean" && !o.verified {
        return output(o, m.fork_obligations(&o.entry)?.script().to_string());
    }
    if o.verified || o.command == "prove" {
        let cpu = matches!(o.command.as_str(), "run" | "rust")
            || (o.command == "build" && o.target.as_deref() != Some("cuda"));
        if (cpu && !auto) || o.command == "reduce" {
            return Err(
                "a verified fork requires automatic scheduling without FIFO diagnostic options"
                    .into(),
            );
        }
        if session.laws.is_none() {
            let certificate = m.fork_obligations(&o.entry)?;
            certificate.verify()?;
            session.laws = Some(certificate);
        }
        let proof = session.laws.as_ref().ok_or("missing net schedule proof")?;
        if o.command == "lean" {
            return output(o, proof.script().to_owned());
        }
        if o.command == "prove" {
            return Ok(format!(
                "Lean verified fork independence and ordered joins in {} reachable net definitions",
                proof.laws().len()
            ));
        }
    }
    if assembly {
        return output(o, hir::net::assembly(sources)?);
    }
    match o.command.as_str() {
        "check" => Ok(format!("checked {} net definitions", m.len())),
        "run" if auto => Ok(m.run_auto(&o.entry, &o.words()?, o.limits)?.to_string()),
        "run" | "reduce" => {
            let (value, stats) = m.run(&o.entry, &o.words()?, o.limits)?;
            if o.stats {
                eprintln!("{stats:?}");
            }
            Ok(value.to_string())
        }
        "ptx" | "cubin" | "sass" => session.gpu_output(o, m.ptx(&o.entry, o.limits)?),
        "build" if o.target.as_deref() == Some("cuda") => {
            if o.no_opt() {
                return Err("CUDA does not support --no-opt".into());
            }
            let image = session.assemble(o, m.ptx(&o.entry, o.limits)?)?;
            opera::standalone(o, &m.gpu_host(&o.entry, o.limits, image)?, true)
        }
        "build" | "rust" => {
            let code = if auto {
                m.rust_auto(&o.entry, o.limits)?
            } else {
                m.rust(&o.entry, o.limits)?
            };
            opera::standalone(o, &code, false)
        }
        _ => Err(
            "net modules support check, lean, prove, run, asm, net, reduce, rust, ptx, cubin, sass and build"
                .into(),
        ),
    }
}

fn indexed_command(o: &Options, sources: &[(&str, &str)], session: &mut Session) -> Result<String> {
    if o.stats || !o.links.is_empty() {
        return Err("checked procedures have no external links or net statistics".into());
    }
    if o.command == "rust" && o.target.as_deref() == Some("cuda") {
        return Err("checked procedures have no CUDA binding".into());
    }
    if session.indexed.is_none() {
        session.indexed = Some(tenet::indexed::parse(sources, &session.contracts)?);
    }
    let proc = session
        .indexed
        .as_ref()
        .ok_or("missing checked procedure")?;
    let plan = proc.plan(!o.no_opt());
    if o.explicit_entry && proc.name() != o.entry {
        return Err(format!("unknown checked procedure {}", o.entry));
    }
    match o.command.as_str() {
        "check" => {
            return Ok(format!(
                "checked {} with {} postconditions (unproved)",
                proc.name(),
                proc.postconditions()
            ))
        }
        "lean" if !o.verified => return output(o, plan.obligations().script().into()),
        "prove" | "run" | "build" | "lean" | "antt" | "rust" => {}
        _ => {
            return Err(
                "checked procedures support check, prove, lean, antt, run, rust and build".into(),
            )
        }
    }
    if session.laws.is_none() {
        let laws = plan.obligations();
        laws.verify()?;
        session.laws = Some(laws);
    }
    if (session.use_antt || o.command == "antt") && session.verified_antt.is_none() {
        let script = proc.antt()?;
        tenet::indexed::verify_antt(&script)?;
        session.verified_antt = Some(script);
    }
    match o.command.as_str() {
        "prove" => Ok(format!(
            "Lean proved the write frame and {} postconditions of {}{}",
            proc.postconditions(),
            proc.name(),
            if session.verified_antt.is_some() {
                ". AnTT checked all access bounds and write permissions"
            } else {
                ""
            }
        )),
        "lean" => output(
            o,
            session
                .laws
                .as_ref()
                .ok_or("missing proof")?
                .script()
                .into(),
        ),
        "antt" => output(
            o,
            session.verified_antt.clone().ok_or("missing AnTT proof")?,
        ),
        _ => opera::checked_output(o, &plan.rust()),
    }
}

/// Keep the observed word private until the independent verifier accepts
/// both the complete translation and this invocation of the source.
fn check_observation(
    o: &Options,
    sources: &[(&str, &str)],
    session: &Session,
    p: &crate::ir::Program,
    f: &crate::ir::Function,
    value: String,
) -> Result<String> {
    let checked = tenet::backends_with_registers(p, f, !o.no_opt())?;
    let mut run = o.clone();
    run.observed = Some(value.clone());
    opera::verdict::check_build(&run, sources, &session.contracts, p, f, &checked)?;
    Ok(value)
}

fn kernel_command(o: &Options, sources: &[(&str, &str)], session: &mut Session) -> Result<String> {
    if o.stats {
        return Err("kernels do not support net statistics".into());
    }
    if o.command == "rust" && matches!(o.target.as_deref(), Some("cuda" | "wasm")) {
        return Err("kernel Rust output requires the host target".into());
    }
    let mut m = kernel::parse(sources)?;
    if o.tests.is_some() && !m.value_entry(&o.entry)? {
        return Err("tests require a kernel with scalar inputs and result".into());
    }
    if o.binary64 {
        return opera::verdict::run_float(o, sources, &session.contracts, &m);
    }
    if o.command == "lean" && o.contracts.is_empty() {
        // A checked proof product publishes the exact script verified,
        // before replacing any induction-proved method.
        let proof = m.obligations()?;
        if o.verified {
            proof.verify()?;
        }
        return output(o, proof.script().into());
    }
    if o.verified || !o.contracts.is_empty() {
        if o.command != "run" || session.contracts.is_empty() {
            return Err("verified pure kernels require run and a separate --contract".into());
        }
        let scalar = m.scalar_source()?;
        let specs: Vec<_> = session
            .contracts
            .iter()
            .map(|(n, s)| (n.as_str(), s.as_str()))
            .collect();
        let p = hir::parse_contract(&[("pure kernel", &scalar)], &specs)?;
        let f = mir::lower(&p, p.function(&o.entry)?, !o.no_opt())?;
        // Run the actual native kernel. Its stdout is the claim, and Lean
        // reads the original kernel, including its own expression precedence.
        let value = opera::standalone(o, &m.rust(&o.entry)?, false)?;
        return check_observation(o, sources, session, &p, &f, value);
    }
    let count = m.induction_count();
    let bounds = m.dependent_count();
    match o.command.as_str() {
        "check" | "prove" if bounds > 0 => {
            let counted = |n, name| {
                let plural = if n == 1 { "" } else { "s" };
                format!("{n} {name}{plural}")
            };
            let mut claims = counted(bounds, "dependent obligation");
            if count > 0 {
                claims.push_str(" and ");
                claims.push_str(&counted(count, "kernel induction law"));
            }
            if o.command == "prove" {
                m.obligations()?.verify()?;
                return Ok(format!("Lean proved {claims}"));
            }
            let methods = counted(m.len(), "kernel method");
            return Ok(format!("checked {methods}, {claims} (Lean not run)"));
        }
        "check" if count > 0 => {
            return Ok(format!(
                "checked {} kernel methods, {count} induction laws (unproved)",
                m.len()
            ))
        }
        "prove" => {
            m.prove_induction()?;
            return Ok(format!("Lean proved {count} kernel induction law(s)"));
        }
        "rust" | "run" | "build" | "cuda" | "ptx" | "cubin" | "sass" if count > 0 => {
            m.prove_induction()?;
        }
        _ => {}
    }
    if count == 0 && bounds == 0 && !session.certify_build && !session.tensor_proof {
        if let Some(output) = opera::bootstrap::application(o, sources, true)? {
            return Ok(output);
        }
    }
    match o.command.as_str() {
        "check" => Ok(format!("checked {} kernel methods", m.len())),
        "cuda" => output(o, m.cuda(&o.entry)?),
        "ptx" | "cubin" | "sass" => session.gpu_output(o, m.ptx(&o.entry)?),
        "build" if o.target.as_deref() == Some("wasm") => {
            let path = o.output.as_deref().ok_or("build needs -o output")?;
            write_file(path, &m.wasm(&o.entry)?, false)
        }
        "build" if o.target.as_deref() == Some("cuda") => {
            if o.no_opt() {
                return Err("CUDA does not support --no-opt".into());
            }
            let image = session.assemble(o, m.ptx(&o.entry)?)?;
            opera::standalone(o, &m.gpu_host(&o.entry, image)?, true)
        }
        "run" | "build" | "rust" => {
            if o.tests.is_some() {
                let program = opera::prepare(o, &m.rust(&o.entry)?, false)?;
                return session.example.insert(ExampleEntry::Kernel(program)).run(o);
            }
            let mut native = o.clone();
            native.word_output = m.word_output(&o.entry)?;
            opera::standalone(&native, &m.rust(&o.entry)?, false)
        }
        _ => {
            Err("kernel modules support check, lean, prove, run, build, ptx, cubin, sass, cuda and rust".into())
        }
    }
}

fn verified_output(o: &Options, checked: &tenet::Translations) -> Result<String> {
    match o.command.as_str() {
        "fpga" => return opera::ice40::verify(&o.entry, &checked.verilog, o.output.as_deref()),
        "equiv" if o.output.is_none() => {
            return Ok(format!(
                "Lean verified scalar result bytes, fusion and emitted payloads for {}",
                o.entry
            ))
        }
        "equiv" => return output(o, checked.proof.script().into()),
        "verilog" => return output(o, checked.verilog.clone()),
        "c" => return output(o, checked.c.clone()),
        _ => {}
    }
    let out = o.output.as_deref().ok_or("expected -o output file")?;
    let (data, executable) = match (o.command.as_str(), opera::target(o)) {
        ("x86", _) => (&checked.x86, false),
        ("obj", "windows-x64") => (&checked.coff_object, false),
        ("obj", "linux-x64") => (&checked.elf_object, false),
        ("build", "linux-x64") => (&checked.elf, true),
        ("build", "windows-x64") => (&checked.pe, true),
        _ => return Err("no checked artifact for this target".into()),
    };
    write_file(out, data, executable)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Tool {
    Sator,
    Opera,
    Tenet,
    Arepo,
}

impl Tool {
    fn name(self) -> &'static str {
        match self {
            Self::Sator => "sator",
            Self::Opera => "opera",
            Self::Tenet => "tenet",
            Self::Arepo => "arepo",
        }
    }
    fn help(self) -> &'static str {
        match self {
            Self::Sator=>HELP,
            Self::Opera=>"OPERA · SATOR compiler\n  opera build [file.sator | directory]\n  opera check [file.sator]\n  opera bootstrap [--verified opera/compiler.sator] -o compiler.wasm\n  opera bootstrap [--source | --native | --target name] [-O0..3] -o file\n  opera help tools",
            Self::Tenet=>"TENET · SATOR proof checker\n  tenet verify compiler.sator --self-host --wasm FILE\n  tenet verify file.sator --unified-wasm COMPILER --wasm FILE --all-targets ELF PTX VERILOG [--entry name] [--contract spec.sator] [--binary64 (--all-inputs [--reference kernel.sator] | --result N -- values...)]\n  tenet verify file.sator --binary64 --all-inputs [--contract spec.sator] --wasm FILE [--elf FILE | --ptx FILE | --verilog FILE] [--entry name] [--unified-wasm COMPILER]\n  tenet verify file.sator --unified-wasm COMPILER --wasm FILE [--elf FILE | --ptx FILE | --verilog FILE] [--contract spec.sator] [--binary64 --result N -- values...]\n  tenet verify file.sator ... --tensor --wasm FILE [--entry name]\n  tenet verify file.sator ... --kernel --wasm FILE [--entry name] [--compiler-wasm SEED | --unified-wasm COMPILER] [--replay INPUT OUTPUT]\n  tenet verify file.sator (--elf FILE | --verilog FILE | --ptx FILE) [--entry name] [--contract spec.sator]\n  tenet verify file.sator --binary64 (--elf FILE | --ptx FILE | --verilog FILE) [--wasm FILE] [--entry name] [--contract spec.sator] --result N -- values...\n  tenet verify file.sator --wasm FILE [--entry name] [--contract spec.sator] [--binary64 --result N -- values...]\n  tenet verify file.sator ... [--binary64] [--wasm FILE] [--contract spec.sator] [--entry name] --evidence DIR [--result N -- values...]\n  tenet evidence file.sator ... [--binary64] [--contract spec.sator] [--entry name] [--no-opt] -o DIR\n  tenet prove [file.sator | directory] [--contract spec.sator]\n  tenet antt file.sator [--contract spec.sator] [-o checked.antt]\n  tenet equiv [file.sator] [--entry name]\n  tenet fpga [file.sator] [--entry name] [-o ice40.v]\n  tenet certificate file.sator [-o proof.lean]",
            Self::Arepo => arepo::HELP,
        }
    }
}

fn run(tool: Tool) -> Result<String> {
    let mut args = env::args_os()
        .skip(1)
        .map(|s| {
            s.into_string()
                .map_err(|_| "expected UTF-8 command arguments")
        })
        .collect::<std::result::Result<Vec<_>, _>>()?
        .into_iter();
    let command = args.next().unwrap_or_else(|| "--help".into());
    if matches!(tool, Tool::Sator | Tool::Arepo) {
        if let Some(result) = arepo::dispatch(&command, args.as_slice()) {
            return result;
        }
    }
    let o = Options::parse(&command, args)?;
    match o.command.as_str() {
        "-h" | "--help" | "help" if o.inputs.is_empty() => return Ok(tool.help().into()),
        "--version" | "-V" => return Ok(format!("{} {}", tool.name(), env!("CARGO_PKG_VERSION"))),
        "bootstrap" if tool == Tool::Opera => return opera::bootstrap::seed(&o),
        "test" if matches!(tool, Tool::Sator | Tool::Arepo) => return arepo::execute(o),
        "verify" if tool == Tool::Tenet => return opera::verdict::run(&o),
        "evidence" if tool == Tool::Tenet => return evidence::write(&o),
        "prove" | "equiv" | "fpga" | "certificate" | "lean" | "antt" if tool == Tool::Tenet => {
            return arepo::execute(o)
        }
        "check" | "build" if tool == Tool::Arepo => return arepo::execute(o),
        _ if matches!(tool, Tool::Tenet | Tool::Arepo) => {
            return Err(format!("unknown command {}\n{}", o.command, tool.help()))
        }
        _ => {}
    }
    match o.command.as_str() {
        "help" if o.inputs == ["tools"] => {
            return Ok(TOOLS.replace("sator ", &format!("{} ", tool.name())))
        }
        "check" | "run" | "net" | "prove" | "equiv" | "fpga" | "certificate" | "lean" | "asm"
        | "antt" | "link" | "build" | "x86" | "verilog" | "ptx" | "serve" | "lib" | "obj" | "c"
        | "header" | "rust" | "cuda" | "cubin" | "sass" | "tensor" | "reduce" => {}
        s => return Err(format!("unknown command {s}\n{HELP}")),
    }
    arepo::execute(o)
}

/// Reuse code for consecutive literal calls. Observations requiring an
/// independent verdict always take the full verification path.
enum ExampleEntry {
    Scalar(crate::ir::Function),
    Kernel(opera::Program),
}

impl ExampleEntry {
    fn run(&self, o: &Options) -> Result<String> {
        match self {
            Self::Scalar(f) => Ok(mir::reduce(f, &o.words()?)?.to_string()),
            Self::Kernel(program) => opera::run_host(program, o, false),
        }
    }
}

/// Only one immutable project and one entry per session. Never share
/// evidence between invocations or read a contract twice during a build.
#[derive(Default)]
struct Session {
    example: Option<ExampleEntry>,
    contracts: Vec<(String, String)>,
    laws: Option<tenet::Obligations>,
    checked: Option<tenet::Translations>,
    indexed: Option<tenet::indexed::Procedure>,
    tensor: Option<tensor::Review>,
    tensor_proof: bool,
    use_antt: bool,
    verified_antt: Option<String>,
    certify_build: bool,
    image: Option<opera::Image>,
}
impl Session {
    fn new(contracts: &[String]) -> Result<Self> {
        Ok(Self {
            contracts: if contracts.is_empty() {
                Vec::new()
            } else {
                load(contracts, "sator")?
            },
            ..Self::default()
        })
    }
    fn assemble(&mut self, o: &Options, ptx: String) -> Result<&[u8]> {
        let sm = o.gpu.unwrap_or(75);
        if !self.image.as_ref().is_some_and(|im| im.matches(sm, &ptx)) {
            self.image = Some(opera::Image::assemble(sm, ptx)?);
        }
        Ok(self
            .image
            .as_ref()
            .ok_or("GPU assembly unavailable")?
            .bytes())
    }
    fn gpu_output(&mut self, o: &Options, ptx: String) -> Result<String> {
        match o.command.as_str() {
            "ptx" => output(o, ptx),
            "cubin" => write_file(
                o.output.as_deref().ok_or("a cubin needs -o output")?,
                self.assemble(o, ptx)?,
                false,
            ),
            "sass" => output(o, opera::disassemble(self.assemble(o, ptx)?)?),
            _ => Err("expected a GPU product".into()),
        }
    }
    fn laws(&mut self, p: &crate::ir::Program) -> Result<&tenet::Obligations> {
        if self.laws.is_none() {
            let obligations = tenet::obligations(p)?;
            obligations.verify()?;
            self.laws = Some(obligations);
        }
        self.laws.as_ref().ok_or_else(|| "proof unavailable".into())
    }
}

fn has_tensor(sources: &[(&str, &str)]) -> bool {
    sources.iter().flat_map(|(_, s)| s.lines()).any(|l| {
        l.split('#')
            .next()
            .unwrap_or("")
            .split(':')
            .skip(1)
            .any(|ty| {
                ty.trim_start()
                    .strip_prefix("Tensor")
                    .is_some_and(|s| s.trim_start().starts_with('('))
            })
    })
}

fn compile(o: Options, files: &[(String, String)], session: &mut Session) -> Result<String> {
    if let Some(entry) = &session.example {
        return entry.run(&o);
    }
    let is_asm = o.inputs.first().is_some_and(|s| s.ends_with(".sasm"));
    if o.command == "link" && !is_asm {
        return Err("link expects .sasm modules".into());
    }
    let sources: Vec<_> = files
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let first_line = sources
        .iter()
        .flat_map(|(_, s)| s.lines())
        .map(|l| l.split('#').next().unwrap_or("").trim())
        .find(|s| !s.is_empty())
        .unwrap_or("");
    let first = first_line.split_whitespace().next();
    let foreign = !is_asm
        && sources
            .iter()
            .flat_map(|(_, s)| s.lines())
            .any(|line| line.split_whitespace().next() == Some("extern"));
    let laws = sources
        .iter()
        .flat_map(|(_, s)| s.lines())
        .any(|line| line.split_whitespace().next() == Some("law"));
    if (o.workers.is_some() || o.bind.is_some())
        && o.command != "serve"
        && !matches!(first, Some("get" | "post"))
    {
        return Err("bind and workers require a service".into());
    }
    if !o.links.is_empty() && !foreign {
        return Err("--link requires explicit extern declarations".into());
    }
    if o.binary64 && (is_asm || first != Some("kernel") || o.verified) {
        return Err("--check-f64 requires a kernel and checks one invocation only".into());
    }
    let dynamic_source = (!is_asm && first == Some("net"))
        || (is_asm && first_line.split_whitespace().eq(["sator", "net", "1"]));
    if o.limit_set
        && !(dynamic_source
            && matches!(
                o.command.as_str(),
                "run" | "reduce" | "build" | "rust" | "ptx" | "cubin" | "sass"
            ))
    {
        return Err("--steps and --nodes apply only to dynamic net execution".into());
    }
    if !is_asm && matches!(first, Some("struct" | "checked")) {
        return indexed_command(&o, &sources, session);
    }
    if session.use_antt || o.command == "antt" {
        return Err("AnTT requires a checked procedure".into());
    }
    if dynamic_source {
        return net_command(&o, &sources, is_asm, session);
    }
    if o.command == "reduce" {
        return Err("reduce expects a dynamic net".into());
    }
    if !is_asm
        && (first == Some("kernel")
            || (first == Some("def") && !foreign && kernel::numeric_source(&sources)))
    {
        return kernel_command(&o, &sources, session);
    }
    if !is_asm && (matches!(o.command.as_str(), "tensor" | "cuda") || has_tensor(&sources)) {
        return tensor_command(&o, &sources, session);
    }
    if foreign
        || (matches!(o.command.as_str(), "lib" | "header" | "rust" | "c")
            && !matches!(opera::target(&o), "cuda" | "swift" | "c")
            && !matches!(first, Some("get" | "post"))
            && !o.explicit_entry
            && !is_asm
            && !o.verified
            && !laws
            && o.contracts.is_empty())
    {
        if opera::target(&o) == "cuda" {
            return Err(
                "scalar CUDA batches require a closed program without foreign calls".into(),
            );
        }
        if o.verified || !o.contracts.is_empty() || is_asm {
            return Err(
                "foreign libraries require explicit .sator sources without proof claims".into(),
            );
        }
        if o.command == "build" {
            return opera::artifact(&o, &ffi::executable(&sources, &o.entry)?);
        }
        let lib = ffi::emit(&sources)?;
        return match o.command.as_str() {
            "lib" | "obj" => opera::artifact(&o, &lib.c),
            "header" => output(&o, lib.header),
            "rust" => output(&o, lib.rust),
            "c" => output(&o, lib.c),
            "check" => Ok("checked foreign signatures (external symbols unverified)".into()),
            _ => {
                Err("foreign declarations require build, obj, lib, c, header, rust or check".into())
            }
        };
    }
    if first == Some("physics") {
        if sources.len() != 1 || !o.contracts.is_empty() {
            return Err("expected one self-contained physical theory".into());
        }
        let proof = physics::obligations(sources[0].0, sources[0].1)?;
        match o.command.as_str() {
            "lean" => {
                if o.verified {
                    proof.verify()?;
                }
                return output(&o, proof.script().to_owned());
            }
            "check" => {
                return Ok(format!(
                    "checked dimensions of {} laws (unproved)",
                    proof.laws().len()
                ))
            }
            "prove" => {
                proof.verify()?;
                return Ok(format!(
                    "Lean verified consistency, domains and physical deductions for {}",
                    proof.laws().join(", ")
                ));
            }
            _ => return Err("physical theories support check, lean and prove".into()),
        }
    }
    if o.command == "serve" || matches!(first, Some("get" | "post")) {
        if is_asm {
            return Err("expected .sator service source".into());
        }
        let svc = if o.contracts.is_empty() {
            service::compile(&sources)?
        } else {
            let specs: Vec<_> = session
                .contracts
                .iter()
                .map(|(n, s)| (n.as_str(), s.as_str()))
                .collect();
            service::compile_contract(&sources, &specs)?
        };
        match o.command.as_str() {
            "check" => {
                return Ok(format!(
                    "checked service with {} laws (unproved)",
                    svc.program().laws.len()
                ))
            }
            "lean" => {
                if o.verified {
                    return output(&o, session.laws(svc.program())?.script().into());
                }
                return output(&o, tenet::obligations(svc.program())?.script().into());
            }
            "serve" | "prove" | "build" | "rust" => {}
            _ => {
                return Err(
                    "service modules support build, serve, check, prove, lean and rust".into(),
                )
            }
        }
        if o.command == "prove"
            || !svc.program().laws.is_empty()
            || !o.contracts.is_empty()
            || o.verified
        {
            session.laws(svc.program())?;
        }
        if o.command == "prove" {
            return Ok("Lean verified service function laws".into());
        }
        let address = o.bind.as_deref().unwrap_or("127.0.0.1:8080");
        if matches!(o.command.as_str(), "build" | "rust") {
            return opera::standalone(&o, &svc.standalone(address, o.workers.unwrap_or(4))?, false);
        }
        let listener = std::net::TcpListener::bind(address).map_err(|e| e.to_string())?;
        eprintln!(
            "listening on {}",
            listener.local_addr().map_err(|e| e.to_string())?
        );
        svc.serve_process(listener, o.workers.unwrap_or(4))?;
        return Ok("stopped".into());
    }
    let p = if is_asm {
        if !o.contracts.is_empty() {
            return Err("a separate .sator contract requires .sator implementations".into());
        }
        assembly::link(&sources)?
    } else if o.contracts.is_empty() {
        hir::parse(&sources)?
    } else {
        let specs: Vec<_> = session
            .contracts
            .iter()
            .map(|(n, s)| (n.as_str(), s.as_str()))
            .collect();
        hir::parse_contract(&sources, &specs)?
    };
    if (o.verified || !o.contracts.is_empty())
        && !matches!(o.command.as_str(), "check" | "lean" | "prove")
    {
        session.laws(&p)?;
    }
    if matches!(o.command.as_str(), "asm" | "link") {
        return output(&o, assembly::emit(&p)?);
    }
    if matches!(o.command.as_str(), "prove" | "lean") {
        if o.command == "lean" && !o.verified {
            return output(&o, tenet::obligations(&p)?.script().to_owned());
        }
        let proof = session.laws(&p)?;
        if o.command == "lean" {
            return output(&o, proof.script().to_owned());
        }
        return Ok(format!(
            "Lean verified laws and fusion for {}",
            proof.laws().join(", ")
        ));
    }
    if o.command == "check" {
        return Ok(format!(
            "methods checked = {}, laws typed = {} (unproved)",
            p.functions.len(),
            p.laws.len()
        ));
    }
    let f = mir::lower(&p, p.function(&o.entry)?, !o.no_opt())?;
    if o.command == "certificate" {
        let certificate = tenet::backends_with_registers(&p, &f, !o.no_opt())?;
        return output(&o, certificate.proof.script().into());
    }
    let batch = opera::target(&o) == "cuda"
        && matches!(
            o.command.as_str(),
            "build" | "lib" | "obj" | "header" | "rust"
        );
    if batch && matches!(o.command.as_str(), "header" | "rust") {
        return output(&o, opera::batch::bindings(&f, o.command == "rust")?);
    }
    if matches!(o.command.as_str(), "equiv" | "fpga")
        || ((o.verified || session.certify_build || !o.contracts.is_empty())
            && (batch
                || matches!(
                    o.command.as_str(),
                    "obj" | "build" | "x86" | "c" | "ptx" | "cubin" | "sass" | "verilog"
                )))
    {
        if session.checked.is_none() {
            let checked = tenet::backends_with_registers(&p, &f, !o.no_opt())?;
            checked.proof.verify()?;
            if o.verified || !o.contracts.is_empty() {
                if is_asm {
                    return Err("independent scalar verification requires .sator source".into());
                }
                opera::verdict::check_build(&o, &sources, &session.contracts, &p, &f, &checked)?;
            }
            session.checked = Some(checked);
        }
        let checked = session.checked.as_ref().ok_or("certificate unavailable")?;
        if matches!(o.command.as_str(), "ptx" | "cubin" | "sass") {
            if o.command != "ptx" {
                eprintln!("Lean checked the PTX. The NVIDIA assembler is trusted.");
            }
            return session.gpu_output(&o, checked.ptx.clone());
        }
        if !batch {
            if o.command == "build" && opera::target(&o) == "wasm" {
                let path = o.output.as_deref().ok_or("expected -o output file")?;
                let bytes = opera::bootstrap::compile(&f, &checked.wasm)?;
                return write_file(path, &bytes, false);
            }
            return verified_output(&o, checked);
        }
    }
    if batch {
        let ptx = if let Some(checked) = &session.checked {
            eprintln!("Lean checked the PTX. The NVIDIA assembler and host wrapper are trusted.");
            checked.ptx.clone()
        } else {
            emit::cuda(&f)?
        };
        let image = session.assemble(&o, ptx)?;
        let source = opera::batch::host(&f, image, o.command == "build")?;
        return opera::gpu_artifact(&o, &source);
    }
    if !is_asm && !session.certify_build && !session.tensor_proof {
        if let Some(output) = opera::bootstrap::application(&o, &sources, false)? {
            return Ok(output);
        }
    }
    if o.command == "obj" {
        return opera::object(&o, &f);
    }
    if o.command == "c" {
        return output(&o, emit::c(&f)?);
    }
    if matches!(o.command.as_str(), "lib" | "header" | "rust") {
        if o.verified || !o.contracts.is_empty() {
            return Err("the external ABI toolchain is outside verified scalar builds".into());
        }
        let lib = ffi::bindings(&f)?;
        return match o.command.as_str() {
            "lib" => opera::artifact(&o, &lib.c),
            "rust" => output(&o, lib.rust),
            _ => output(&o, lib.header),
        };
    }
    if o.command == "verilog" {
        return output(&o, emit::verilog(&f)?);
    }
    if matches!(o.command.as_str(), "ptx" | "cubin" | "sass") {
        return session.gpu_output(&o, emit::cuda(&f)?);
    }
    if o.command == "build" || o.command == "x86" {
        let path = o.output.as_deref().ok_or("expected -o output file")?;
        if o.command == "x86" {
            let bytes = if o.no_opt() {
                native::stack_body(&f)?
            } else {
                native::body(&f)?
            };
            return write_file(path, &bytes, false);
        }
        let target = match opera::target(&o) {
            "wasm" => return write_file(path, &emit::wasm(&f)?, false),
            "macos-arm64" | "macos-x64" => {
                return opera::artifact(&o, &ffi::scalar_executable(&f)?)
            }
            "linux-x64" => native::Target::Linux,
            "windows-x64" => native::Target::Windows,
            _ => return Err("choose --target linux-x64 or windows-x64".into()),
        };
        return write_file(
            path,
            &native::executable_with_registers(&f, target, !o.no_opt())?,
            true,
        );
    }
    if o.command == "net" {
        return output(&o, mir::dump(&f)?);
    }
    if o.tests.is_some() && !o.verified && o.contracts.is_empty() {
        return session.example.insert(ExampleEntry::Scalar(f)).run(&o);
    }
    let (v, stats) = mir::reduce_with_stats(&f, &o.words()?)?;
    let value = if o.verified || !o.contracts.is_empty() {
        if is_asm {
            return Err("independent scalar verification requires .sator source".into());
        }
        check_observation(&o, &sources, session, &p, &f, v.to_string())?
    } else {
        v.to_string()
    };
    if o.stats {
        eprintln!("{stats:?}");
    }
    Ok(value)
}

fn stdout(text: &str) -> Result<()> {
    let newline = if text.is_empty() || text.ends_with('\n') {
        ""
    } else {
        "\n"
    };
    write!(io::stdout().lock(), "{text}{newline}").map_err(|e| e.to_string())
}

pub fn main(tool: Tool) -> ExitCode {
    match run(tool).and_then(|text| stdout(&text)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            let _ = writeln!(io::stderr().lock(), "{}: {e}", tool.name());
            ExitCode::FAILURE
        }
    }
}
