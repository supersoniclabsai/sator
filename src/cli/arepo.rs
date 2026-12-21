//! File-local build plans and package commands. See proof/Build.lean and proof/Project.lean.
mod commands;
mod dependencies;
mod github;
mod header;
mod inputs;
mod install;
mod publish;
mod testing;

use crate::cli::{opera, Optimization, Options, Result};
pub(super) use commands::{dispatch, HELP};
use inputs::Files;
use std::path::Path;
pub(super) use testing::Selection;

fn digest(hash: sha2::Sha256) -> String {
    use sha2::Digest;
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for byte in hash.finalize() {
        write!(hex, "{byte:02x}").unwrap();
    }
    hex
}
// Keep explicit binding targets visible to the selected backend. A
// separate :wasm product sets the target only on its own cloned options.
fn binding_target(command: &str, target: Option<&str>) -> bool {
    matches!(
        (command, target),
        ("rust", Some("cuda" | "wasm")) | ("header", Some("cuda"))
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Product {
    Binary,
    Object,
    Library,
    Wasm,
    Verilog,
    Ptx,
    Cubin,
    Sass,
    Cuda,
    Assembly,
    X86,
    C,
    Header,
    Rust,
    Proof,
    Antt,
    Certificate,
}

impl Product {
    fn parse(name: &str) -> Result<Self> {
        Ok(match name {
            "binary" => Self::Binary,
            "object" => Self::Object,
            "library" => Self::Library,
            "wasm" => Self::Wasm,
            "verilog" => Self::Verilog,
            "ptx" => Self::Ptx,
            "cubin" => Self::Cubin,
            "sass" => Self::Sass,
            "cuda" => Self::Cuda,
            "asm" => Self::Assembly,
            "x86" => Self::X86,
            "c" => Self::C,
            "header" => Self::Header,
            "rust" => Self::Rust,
            "proof" => Self::Proof,
            "antt" => Self::Antt,
            "certificate" => Self::Certificate,
            _ => return Err(format!("unknown build product ':{name}'")),
        })
    }

    fn configure(self, o: &mut Options) -> Result<&'static str> {
        let win = opera::target(o) == "windows-x64";
        let (command, ext) = match self {
            Self::Binary if opera::target(o) == "c" => ("build", ".c"),
            Self::Binary if opera::target(o) == "swift" => ("build", ".swift"),
            Self::Binary if opera::target(o) == "wasm" => ("build", ".wasm"),
            Self::Binary => (
                "build",
                if win || cfg!(windows) && opera::target(o) == "cuda" {
                    ".exe"
                } else {
                    ""
                },
            ),
            Self::Object => (
                "obj",
                if win || cfg!(windows) && opera::target(o) == "cuda" {
                    ".obj"
                } else {
                    ".o"
                },
            ),
            Self::Library => (
                "lib",
                match opera::target(o) {
                    "swift" => ".swift",
                    "c" => ".c",
                    "windows-x64" => ".dll",
                    "cuda" if cfg!(windows) => ".dll",
                    "macos-arm64" | "macos-x64" => ".dylib",
                    _ => ".so",
                },
            ),
            Self::Wasm => {
                o.target = Some("wasm".into());
                ("build", ".wasm")
            }
            Self::Verilog => ("verilog", ".v"),
            Self::Ptx => ("ptx", ".ptx"),
            Self::Cubin => ("cubin", ".cubin"),
            Self::Sass => ("sass", ".sass"),
            Self::Cuda => ("cuda", ".cu"),
            Self::Assembly => ("asm", ".sasm"),
            Self::X86 => ("x86", ".bin"),
            Self::C => ("c", ".c"),
            Self::Header => ("header", ".h"),
            Self::Rust => ("rust", ".rs"),
            Self::Proof => {
                o.verified = true;
                ("lean", ".lean")
            }
            Self::Antt => ("antt", ".antt"),
            Self::Certificate => ("equiv", ".certificate.lean"),
        };
        o.command = command.into();
        if !matches!(self, Self::Binary | Self::Library) {
            o.links.clear();
        }
        if !matches!(
            self,
            Self::Binary | Self::Rust | Self::Ptx | Self::Cubin | Self::Sass
        ) {
            o.limit_set = false;
        }
        if !binding_target(command, o.target.as_deref())
            && !matches!(
                self,
                Self::Binary | Self::Library | Self::Wasm | Self::Object
            )
        {
            o.target = None;
        }
        Ok(ext)
    }
}

#[derive(Default)]
struct Plan {
    declared: bool,
    source: Option<String>,
    version: Option<String>,
    name: Option<String>,
    entry: Option<String>,
    target: Option<String>,
    gpu: Option<u8>,
    products: Vec<Product>,
    verify: bool,
    optimization: Optimization,
    links: Vec<String>,
    contracts: Vec<String>,
    dependencies: Vec<dependencies::Pin>,
    bind: Option<String>,
    workers: Option<usize>,
    steps: Option<usize>,
    nodes: Option<usize>,
}

fn basename(root: &str, declared: Option<&str>) -> Result<String> {
    let name = declared
        .or_else(|| Path::new(root).file_stem()?.to_str())
        .ok_or("missing output name")?;
    let device = name.split('.').next().unwrap_or("").to_ascii_uppercase();
    if name.is_empty()
        || name.starts_with('.')
        || name.ends_with(['.', ' '])
        || name
            .chars()
            .any(|c| c.is_control() || "/\\:<>\"|?*".contains(c))
        || matches!(device.as_str(), "CON" | "PRN" | "AUX" | "NUL")
        || device.len() == 4
            && (device.starts_with("COM") || device.starts_with("LPT"))
            && device.as_bytes()[3].is_ascii_digit()
    {
        return Err(format!(
            "expected a portable output name without a directory, got '{name}'"
        ));
    }
    Ok(name.into())
}

fn defaults(files: &Files, output: Option<&str>) -> Product {
    let src: Vec<_> = files
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let first = src
        .iter()
        .flat_map(|(_, s)| s.lines())
        .filter_map(|l| l.split('#').next()?.split_whitespace().next())
        .next();
    if first == Some("physics") {
        Product::Proof
    } else if matches!(
        output.and_then(|p| Path::new(p).extension()?.to_str()),
        Some("so" | "dll" | "dylib")
    ) && crate::cli::has_tensor(&src)
    {
        Product::Library
    } else {
        Product::Binary
    }
}

pub(super) fn execute(o: Options) -> Result<String> {
    project(o, None)
}

fn project(mut o: Options, install: Option<install::Destination>) -> Result<String> {
    if o.tests.is_some() {
        if o.inputs.len() > 1 || o.inputs.first().is_some_and(|p| p.ends_with(".sasm")) {
            return Err("test expects one project directory or .sator source".into());
        }
        o.command = "run".into();
    }
    inputs::discover(&mut o)?;
    let mut plan = Plan::default();
    let sources = inputs::read(&mut o, &mut plan)?;
    if !o.explicit_entry {
        if let Some(entry) = plan.entry.take() {
            o.entry = entry;
            o.explicit_entry = true;
        }
    }
    if !o.limit_set
        && matches!(
            o.command.as_str(),
            "build" | "reduce" | "run" | "rust" | "ptx" | "cubin" | "sass"
        )
    {
        if let Some(n) = plan.steps {
            o.limits.steps = n;
            o.limit_set = true;
        }
        if let Some(n) = plan.nodes {
            o.limits.nodes = n;
            o.limit_set = true;
        }
    }
    if matches!(o.command.as_str(), "serve" | "build" | "rust") {
        o.bind = o.bind.or(plan.bind);
        o.workers = o.workers.or(plan.workers);
    }
    if matches!(o.command.as_str(), "obj" | "lib" | "build")
        || binding_target(&o.command, plan.target.as_deref())
    {
        o.target = o.target.or(plan.target);
    }
    o.gpu = plan.gpu;
    o.optimization.get_or_insert(plan.optimization);
    if !matches!(o.command.as_str(), "check" | "lean" | "certificate") {
        o.verified |= plan.verify;
    }
    o.check_level(
        o.command == "build"
            && (plan.products.contains(&Product::Certificate)
                || plan.products.contains(&Product::Proof)),
    )?;
    let mut session = crate::cli::Session::new(&o.contracts)?;
    session.use_antt = plan.products.contains(&Product::Antt);
    if o.tests.is_some() {
        return testing::run(o, sources, session);
    }
    let files = sources.into_files();
    if o.command != "build" {
        return crate::cli::compile(o, &files, &mut session);
    }
    if plan.products.is_empty() {
        plan.products.push(defaults(&files, o.output.as_deref()));
    }
    session.certify_build = plan.products.contains(&Product::Certificate);
    // A tensor proof covers its exact Wasm buffer even if :wasm comes first.
    session.tensor_proof = plan.products.contains(&Product::Proof);
    if !o.links.is_empty()
        && !plan
            .products
            .iter()
            .any(|p| matches!(p, Product::Binary | Product::Library))
    {
        return Err("link needs a binary or library product".into());
    }
    if o.output.is_some() {
        if plan.products.len() != 1 {
            return Err("a single -o path cannot hold several products".into());
        }
        plan.products[0].configure(&mut o)?;
        return crate::cli::compile(o, &files, &mut session);
    }
    let name = basename(&o.inputs[0], plan.name.as_deref())?;
    let mut batch = if let Some(dest) = install {
        if plan.name.is_none()
            || !plan.products.contains(&Product::Binary)
            || opera::target(&o) != opera::target(&Options::new("build"))
        {
            return Err("install requires a named package with a host :binary product".into());
        }
        dest.batch(&name, plan.version.as_deref())?
    } else {
        publish::Batch::new(&o.inputs[0])?
    };
    let mut jobs = Vec::new();
    for product in plan.products {
        let mut job = o.clone();
        let ext = product.configure(&mut job)?;
        let executable = product == Product::Binary && matches!(ext, "" | ".exe");
        job.output = Some(batch.path(&format!("{name}{ext}"), executable)?);
        jobs.push(job);
    }
    for job in jobs {
        crate::cli::compile(job, &files, &mut session)?;
    }
    let report = batch.publish()?;
    Ok(match plan.version {
        Some(v) => format!("{name} v{v}\n{report}"),
        None => report,
    })
}
