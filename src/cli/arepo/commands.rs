//! Package commands have a separate argument surface from compiler stages.
use super::{basename, dependencies, inputs, install, publish, testing, Options, Plan, Result};
use crate::cli::write_file;
use serde_json::json;
use std::fs;
use std::path::Path;

pub(in crate::cli) const HELP: &str = "\
AREPO · SATOR package manager
  arepo new NAME [--lib]
  arepo init [directory] [--name NAME] [--lib]
  arepo add [--path] DIR [--project DIR]
  arepo add --github OWNER/REPO@TAG [--project DIR]
  arepo publish --github OWNER/REPO [--project DIR] [--dry-run] [--index DIR]
  arepo add NAME@VERSION --index DIR [--project DIR]
  arepo remove NAME [--project DIR]
  arepo tree [directory]
  arepo list [directory]
  arepo metadata [directory]
  arepo check [directory]
  arepo test [directory] [--list] [--filter TEXT] [--fail-fast] [--json]
  arepo build [directory]
  arepo clean [directory]
  arepo install [--path DIR] [--root DIR] [--force]
  arepo install --list [--root DIR]
  arepo uninstall NAME [--root DIR]

Use add to snapshot local or GitHub dependencies into vendor/ and pin them in sator.sator.
Use metadata to inspect paths, pins, proof settings and planned outputs as JSON.
Commands go under ROOT/bin. ROOT defaults to SATOR_HOME or ~/.sator.
These project commands are also available through sator. See arepo help test.";

pub(in crate::cli) fn dispatch(command: &str, args: &[String]) -> Option<Result<String>> {
    let topic = match args {
        [topic] if command == "help" => Some(topic.as_str()),
        [flag] if matches!(flag.as_str(), "--help" | "-h") => Some(command),
        _ => None,
    };
    if let Some(topic) = topic {
        match topic {
            "test" => return Some(Ok(testing::HELP.into())),
            "packages" | "new" | "init" | "list" | "install" | "uninstall" | "clean" | "add"
            | "publish" | "remove" | "tree" | "metadata" => return Some(Ok(HELP.into())),
            _ => {}
        }
    }
    match command {
        "new" | "init" | "list" | "install" | "uninstall" | "clean" | "add" | "remove" | "tree"
        | "publish" | "metadata" => Some(package(command, args)),
        _ => None,
    }
}

fn package(command: &str, args: &[String]) -> Result<String> {
    let mut path = None;
    let mut name = None;
    let mut index = None;
    let mut dry_run = false;
    let mut github = false;
    let mut library = false;
    let mut root = None;
    let mut project = None;
    let mut force = false;
    let mut installed = false;
    let mut args = args.iter().map(String::as_str);
    fn value<'a>(s: Option<&'a str>, flag: &str) -> Result<&'a str> {
        s.filter(|v| !v.is_empty() && !v.starts_with('-'))
            .ok_or_else(|| format!("missing value for {flag}"))
    }
    while let Some(arg) = args.next() {
        match arg {
            "--lib" if !library && matches!(command, "new" | "init") => library = true,
            "--name" if command == "init" && name.is_none() => {
                name = Some(value(args.next(), arg)?);
            }
            "--index" if matches!(command, "add" | "publish") && index.is_none() => {
                index = Some(Path::new(value(args.next(), arg)?))
            }
            "--dry-run" if command == "publish" && !dry_run => dry_run = true,
            "--github" if matches!(command, "add" | "publish") && path.is_none() => {
                github = true;
                path = Some(value(args.next(), arg)?);
            }
            "--path" if matches!(command, "install" | "add") && path.is_none() => {
                path = Some(value(args.next(), arg)?)
            }
            "--project" if matches!(command, "add" | "remove" | "publish") && project.is_none() => {
                project = Some(value(args.next(), arg)?)
            }
            "--root" if matches!(command, "install" | "uninstall") && root.is_none() => {
                root = Some(value(args.next(), arg)?)
            }
            "--force" if command == "install" && !force => force = true,
            "--list" if command == "install" && !installed => installed = true,
            s if s.starts_with('-') => return Err(format!("unexpected option {s} for {command}")),
            _ if path.is_none() => path = Some(arg),
            _ => return Err(format!("unexpected argument '{arg}' for {command}")),
        }
    }
    match command {
        "new" => {
            let name = path.ok_or("expected a package name")?;
            package_name(name)?;
            fs::create_dir(name).map_err(|e| format!("{name} ({e})"))?;
            let report = init(Path::new(name), Some(name), library)?;
            write_file(&format!("{name}/.gitignore"), b"/build/\n", false)?;
            Ok(report)
        }
        "init" => init(Path::new(path.unwrap_or(".")), name, library),
        "publish" if github => super::github::release(
            Path::new(project.unwrap_or(".")),
            path.unwrap(),
            dry_run,
            index,
        ),
        "publish" => Err("expected --github OWNER/REPO".into()),
        "add" if github && index.is_some() => Err("choose --github or --index".into()),
        "add" if index.is_some() => super::github::indexed(
            Path::new(project.unwrap_or(".")),
            index.unwrap(),
            path.ok_or("expected NAME@VERSION")?,
        ),
        "add" if github => {
            super::github::add(Path::new(project.unwrap_or(".")), path.unwrap(), None)
        }
        "add" | "remove" => dependencies::edit(
            Path::new(project.unwrap_or(".")),
            command == "add",
            path.ok_or(if command == "add" {
                "expected a package path"
            } else {
                "expected a dependency name"
            })?,
        ),
        "install" if installed => {
            if path.is_some() || force {
                return Err("--list cannot be combined with a package or --force".into());
            }
            install::list(root)
        }
        "install" => {
            let mut o = Options::new("build");
            o.inputs.extend(path.map(str::to_owned));
            super::project(o, Some(install::Destination::new(root, force)?))
        }
        "uninstall" => install::uninstall(root, path.ok_or("expected an installed name")?),
        "clean" => {
            let mut o = Options::new("clean");
            o.inputs.extend(path.map(str::to_owned));
            inputs::discover(&mut o)?;
            publish::clean(&o.inputs[0])
        }
        _ => list(path, command),
    }
}

pub(super) fn package_name(name: &str) -> Result<()> {
    basename(name, Some(name))?;
    if name.starts_with('-')
        || !name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
    {
        return Err(
            "use letters, digits, underscores or internal hyphens for the package name".into(),
        );
    }
    Ok(())
}

fn init(dir: &Path, name: Option<&str>, library: bool) -> Result<String> {
    let root = fs::canonicalize(dir).map_err(|e| format!("{} ({e})", dir.display()))?;
    if !root.is_dir() {
        return Err(format!("expected a directory, got {}", dir.display()));
    }
    let name = name
        .or_else(|| root.file_name()?.to_str())
        .ok_or("specify --name NAME")?;
    package_name(name)?;
    let manifest = dir.join("sator.sator");
    if inputs::present(&manifest)? {
        return Err(format!("{} already exists", manifest.display()));
    }
    let (stem, source, test, products) = if library {
        (
            "lib",
            "def twice(x : U32) : U32\n  x + x\nend\n",
            "test \"double a word\" do\n  twice(21) == 42\n  twice(2147483648) == 0\nend\n",
            "entry :twice\n  emit :object",
        )
    } else {
        (
            "main",
            "def main() : U32\n  42\nend\n",
            "test \"answer\" do\n  main() == 42\nend\n",
            "emit :binary",
        )
    };
    let file = format!("{stem}.sator");
    let src = format!("src/{file}");
    let selected = if inputs::present(&root.join(&src))? {
        &src
    } else {
        &file
    };
    let create = |p: &Path, text: &str| write_file(&inputs::utf8(p)?, text.as_bytes(), false);
    let settings = if inputs::present(&root.join(selected))? {
        // An embedded build block cannot become a child of a new manifest.
        let path = root.join(selected);
        let full = fs::canonicalize(&path).map_err(|e| e.to_string())?;
        if !full.is_file() || !full.starts_with(&root) {
            return Err(format!("expected a local source at {selected}"));
        }
        let mut budget = 16 * 1024 * 1024;
        let mut text = inputs::text(&path, &mut budget)?;
        super::header::extract(selected, &mut text, false, &mut Plan::default())?;
        if library {
            "emit :object"
        } else {
            "emit :binary"
        }
    } else {
        let tests = root.join("tests");
        super::publish::directory(&tests)?;
        create(&tests.join(&file), test)?;
        create(&root.join(&file), source)?;
        products
    };
    let content = format!(
        "build do\n  name \"{name}\"\n  version \"0.1.0\"\n  source \"{selected}\"\n  {settings}\nend\n"
    );
    create(&manifest, &content)?;
    Ok(format!("created {}", manifest.display()))
}

fn list(path: Option<&str>, command: &str) -> Result<String> {
    let mut o = Options::new(if command == "metadata" {
        "build"
    } else {
        "list"
    });
    o.inputs.extend(path.map(str::to_owned));
    inputs::discover(&mut o)?;
    let mut plan = Plan::default();
    let files = inputs::read(&mut o, &mut plan)?;
    let name = basename(&o.inputs[0], plan.name.as_deref())?;
    if command == "metadata" {
        return metadata(o, plan, files, &name);
    }
    let mut lines = vec![match plan.version {
        Some(v) => format!("{name} v{v}"),
        None => name,
    }];
    if command == "tree" {
        files.packages.tree(&plan.dependencies, &mut lines);
    } else {
        lines.extend(files.into_files().into_iter().map(|(path, _)| path));
    }
    Ok(lines.join("\n"))
}

/// Describe build inputs without running a compiler or creating output directories.
fn metadata(mut o: Options, mut plan: Plan, files: inputs::Sources, name: &str) -> Result<String> {
    let path = Path::new(&o.inputs[0]);
    let dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let root = fs::canonicalize(dir).map_err(publish::display)?;
    let relative = |path: &str| -> Result<String> {
        let full = fs::canonicalize(path).map_err(publish::display)?;
        let p = full.strip_prefix(&root).unwrap_or(&full);
        Ok(inputs::utf8(p)?.replace(std::path::MAIN_SEPARATOR, "/"))
    };
    let paths = |items: &[String]| {
        items
            .iter()
            .map(|p| relative(p))
            .collect::<Result<Vec<_>>>()
    };
    let tests = paths(&testing::files(path, &files.local)?)?;
    let sources = files
        .local
        .iter()
        .map(|(p, _)| relative(p))
        .collect::<Result<Vec<_>>>()?;
    let packages = files.packages.metadata();
    let direct = plan
        .dependencies
        .iter()
        .map(|p| &p.name)
        .collect::<Vec<_>>();
    if plan.products.is_empty() {
        plan.products
            .push(super::defaults(&files.into_files(), None));
    }
    o.target = plan.target;
    let mut outputs = Vec::new();
    for product in plan.products {
        let ext = product.configure(&mut o.clone())?;
        let output = format!("build/{name}{ext}");
        if outputs.contains(&output) {
            return Err(format!("two products have destination {output}"));
        }
        outputs.push(output);
    }
    let manifest = path
        .file_name()
        .filter(|n| *n == "sator.sator")
        .map(|_| "sator.sator");
    let data = json!({
        "format_version": 1,
        "root": inputs::utf8(&root)?, "manifest": manifest,
        "name": name, "version": plan.version,
        "sources": sources, "tests": tests,
        "dependencies": direct, "packages": packages,
        "build": {
            "entry": plan.entry, "target": super::opera::target(&o), "gpu": plan.gpu,
            "outputs": outputs, "optimize": plan.optimization != super::Optimization::O0,
            "optimization_level": plan.optimization as u8, "verify": plan.verify,
            "contracts": paths(&o.contracts)?, "links": paths(&o.links)?,
            "steps": plan.steps, "nodes": plan.nodes,
            "workers": plan.workers, "bind": plan.bind,
        }
    });
    serde_json::to_string_pretty(&data).map_err(|e| e.to_string())
}
