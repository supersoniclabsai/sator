use super::{dependencies::Graph, header, Options, Plan, Result};
use std::collections::HashSet;
use std::fs;
use std::io::Read;
use std::path::{Component, Path, PathBuf};

pub(crate) type Files = Vec<(String, String)>;

pub(super) struct Sources {
    pub local: Files,
    pub packages: Graph,
}

impl Sources {
    pub(super) fn into_files(mut self) -> Files {
        self.local.extend(self.packages.files);
        self.local
    }
}

pub(super) fn text(path: &Path, budget: &mut u64) -> Result<String> {
    let mut text = String::new();
    fs::File::open(path)
        .and_then(|f| f.take(*budget + 1).read_to_string(&mut text))
        .map_err(|e| format!("{} ({e})", path.display()))?;
    *budget = budget
        .checked_sub(text.len() as u64)
        .ok_or("input exceeds 16 MiB")?;
    Ok(text)
}

// Only a truly absent entry permits a fallback. Dangling links, invalid
// manifests, directories and I/O errors never select another program.
pub(super) fn present(path: &Path) -> Result<bool> {
    match fs::symlink_metadata(path) {
        Ok(_) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("{} ({e})", path.display())),
    }
}

pub(super) fn discover(o: &mut Options) -> Result<()> {
    if matches!(o.command.as_str(), "link" | "reduce") {
        return Ok(());
    }
    let dir = match &o.inputs[..] {
        [] => Path::new(""),
        [path] if Path::new(path).is_dir() => Path::new(path),
        _ => return Ok(()),
    };
    let manifest = dir.join("sator.sator");
    let input = if present(&manifest)? {
        manifest
    } else {
        dir.join("main.sator")
    };
    o.inputs = vec![utf8(&input)?];
    Ok(())
}

fn checked(path: &Path) -> Result<PathBuf> {
    let full = fs::canonicalize(path).map_err(|e| format!("{} ({e})", path.display()))?;
    if !full.is_file() {
        return Err(format!("expected a regular file, got {}", path.display()));
    }
    Ok(full)
}

/// Resolve file dependencies by source location, never by a search path.
fn resolve(root: &Path, base: &Path, name: &str, source: bool) -> Result<PathBuf> {
    let relative = Path::new(name);
    if relative.components().any(|c| {
        !matches!(
            c,
            Component::Normal(_) | Component::CurDir | Component::ParentDir
        )
    }) || name.contains(':')
        || name.contains('\\')
    {
        return Err(format!("expected a local path using '/' in '{name}'"));
    }
    let mut path = base.join(relative);
    if source && path.extension().is_none() {
        path.set_extension("sator");
    }
    let full = checked(&path)?;
    if !full.starts_with(root) {
        return Err(format!("'{name}' leaves the project directory"));
    }
    Ok(full)
}

pub(super) fn utf8(path: &Path) -> Result<String> {
    path.to_str()
        .map(str::to_owned)
        .ok_or_else(|| "expected a UTF-8 project path".into())
}

struct Modules {
    files: Files,
    budget: u64,
    visiting: HashSet<PathBuf>,
    seen: HashSet<PathBuf>,
    manifest: Option<String>,
}

impl Modules {
    fn visit(&mut self, path: &Path, root: &Path, plan: &mut Plan, main: bool) -> Result<()> {
        let full = checked(path)?;
        if !full.starts_with(root) {
            return Err(format!("{} leaves the project directory", path.display()));
        }
        if self.visiting.contains(&full) {
            return Err(format!("cyclic require of {}", path.display()));
        }
        if !self.seen.insert(full.clone()) {
            return Ok(());
        }
        if self.visiting.len() >= 128 || self.seen.len() > 1024 {
            return Err("module count or dependency depth exceeded".into());
        }
        if path.extension().and_then(|s| s.to_str()) != Some("sator") {
            return Err(format!("expected a .sator source, got {}", path.display()));
        }
        self.visiting.insert(full.clone());
        let name = utf8(path)?;
        let mut text = if let Some(replacement) = self.manifest.take() {
            self.budget = self
                .budget
                .checked_sub(replacement.len() as u64)
                .ok_or("input exceeds 16 MiB")?;
            replacement
        } else {
            text(&full, &mut self.budget)?
        };
        let deps = header::extract(&name, &mut text, main, plan)?;
        if main && path.file_name().is_some_and(|n| n == "sator.sator") {
            if !plan.declared || text.lines().any(|s| !header::line_content(s).is_empty()) {
                return Err(format!("{name} expects a build block and optional require or dependency lines. Place program definitions in the source file"));
            }
            let source = if let Some(ref source) = plan.source {
                source.as_str()
            } else if present(&root.join("src/main.sator"))? {
                "src/main.sator"
            } else {
                "main.sator"
            };
            let source = resolve(root, root, source, true)?;
            self.visit(&source, root, plan, false)?;
        } else {
            if main
                && (plan.source.is_some()
                    || plan.version.is_some()
                    || !plan.dependencies.is_empty())
            {
                return Err(
                    "source, version and dependency belong in a sator.sator manifest".into(),
                );
            }
            self.files.push((name, text));
        }
        for dep in deps {
            let module = resolve(
                root,
                full.parent().ok_or("missing module directory")?,
                &dep,
                true,
            )?;
            self.visit(&module, root, plan, false)?;
        }
        self.visiting.remove(&full);
        Ok(())
    }
}

pub(super) fn read(o: &mut Options, plan: &mut Plan) -> Result<Sources> {
    resolve_inputs(o, plan, None)
}

/// Resolve a proposed manifest exactly as a build would, before replacing the old one.
pub(super) fn validate_manifest(path: &Path, proposed: &str) -> Result<()> {
    let mut o = Options::new("list");
    o.inputs.push(utf8(path)?);
    resolve_inputs(&mut o, &mut Plan::default(), Some(proposed.to_owned()))?;
    Ok(())
}

fn resolve_inputs(o: &mut Options, plan: &mut Plan, proposed: Option<String>) -> Result<Sources> {
    if o.inputs.is_empty() {
        return Err("expected a source file".into());
    }
    if o.inputs[0].ends_with(".sasm") {
        return Ok(Sources {
            local: crate::cli::load(&o.inputs, "sasm")?,
            packages: Graph::default(),
        });
    }
    let manifest = Path::new(&o.inputs[0])
        .file_name()
        .is_some_and(|n| n == "sator.sator");
    if manifest && o.inputs.len() != 1 {
        return Err("declare additional manifest inputs with require".into());
    }
    let mut modules = Modules {
        files: Vec::new(),
        budget: 16 * 1024 * 1024,
        visiting: HashSet::new(),
        seen: HashSet::new(),
        manifest: proposed,
    };
    let mut packages = Graph::default();
    for (i, path) in o.inputs.iter().enumerate() {
        let source = checked(Path::new(path))?;
        let root = source.parent().ok_or("missing project directory")?;
        if manifest {
            let parent = Path::new(path)
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            if root != fs::canonicalize(parent).map_err(|e| e.to_string())? {
                return Err("manifest leaves the project directory".into());
            }
        }
        modules.visit(Path::new(path), root, plan, i == 0)?;
        if i == 0 {
            packages = Graph::resolve(root, plan, &mut modules.budget, &mut modules.seen)?;
            for file in &plan.contracts {
                o.contracts.push(utf8(&resolve(root, root, file, true)?)?);
            }
            if matches!(o.command.as_str(), "lib" | "build") {
                for file in &plan.links {
                    let path = resolve(root, root, file, false)?;
                    let mut start = [0u8; 8];
                    fs::File::open(&path)
                        .and_then(|mut f| f.read_exact(&mut start))
                        .map_err(|e| format!("{file} ({e})"))?;
                    // Keep linker scripts out of declarative object inputs.
                    if !start.starts_with(b"\x7fELF")
                        && !start.starts_with(b"\x64\x86")
                        && !start.starts_with(b"\xcf\xfa\xed\xfe")
                        && &start != b"!<arch>\n"
                        && !start.starts_with(b"\xCA\xFE\xBA\xBE")
                    {
                        return Err(format!("expected a native object or library at '{file}'"));
                    }
                    o.links.push(utf8(&path)?);
                }
            }
        }
    }
    Ok(Sources {
        local: modules.files,
        packages,
    })
}
