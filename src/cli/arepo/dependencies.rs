//! Explicit local imports. The pin and the snapshot travel with a project.
//! Only 'add' reads another project. Compiling needs no registry or cache.
use super::commands::package_name;
use super::publish::{self, display, regular};
use super::{header, inputs, Files, Options, Plan, Product, Result};
use crate::cli::{compile, Session};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Pin {
    pub name: String,
    version: String,
    digest: String,
}

impl Pin {
    pub(super) fn parse(value: &str) -> Result<Self> {
        let (id, checksum) = value
            .split_once(',')
            .ok_or("expected a package identity and checksum")?;
        let (name, version) = header::quoted(id.trim())?
            .split_once('@')
            .ok_or("expected name@version")?;
        package_name(name)?;
        header::version(version)?;
        let digest = header::quoted(checksum.trim())?;
        if digest.len() != 64
            || !digest
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        {
            return Err("expected a lowercase SHA-256 checksum".into());
        }
        Ok(Self {
            name: name.into(),
            version: version.into(),
            digest: digest.into(),
        })
    }

    fn line(&self) -> String {
        format!(
            "dependency \"{}@{}\", \"{}\"",
            self.name, self.version, self.digest
        )
    }

    fn file(&self) -> String {
        format!(
            "{}-{}-{}.sator",
            self.name,
            self.version,
            &self.digest[..12]
        )
    }

    fn label(&self) -> String {
        format!("{} v{}", self.name, self.version)
    }
}

fn checksum(text: &str) -> String {
    super::digest(Sha256::new_with_prefix(text.as_bytes()))
}

struct Snapshot {
    pin: Pin,
    raw: String,
    children: Vec<Pin>,
}

#[derive(Default)]
pub(super) struct Graph {
    nodes: BTreeMap<String, Snapshot>,
    pub files: Files,
}

impl Graph {
    pub(super) fn resolve(
        root: &Path,
        plan: &Plan,
        budget: &mut u64,
        seen: &mut HashSet<PathBuf>,
    ) -> Result<Self> {
        if plan.dependencies.is_empty() {
            return Ok(Self::default());
        }
        let vendor = root.join("vendor");
        if !fs::symlink_metadata(&vendor).is_ok_and(|m| m.file_type().is_dir()) {
            return Err(format!(
                "missing or invalid dependency directory {}",
                vendor.display()
            ));
        }
        let mut resolver = Resolver {
            vendor,
            budget,
            seen,
            active: HashSet::new(),
            graph: Self::default(),
        };
        if let Some(name) = &plan.name {
            resolver.active.insert(name.to_ascii_lowercase());
        }
        for pin in &plan.dependencies {
            resolver.visit(pin)?;
        }
        Ok(resolver.graph)
    }

    pub(super) fn metadata(&self) -> Vec<serde_json::Value> {
        self.nodes
            .values()
            .map(|s| {
                serde_json::json!({
                    "name": s.pin.name, "version": s.pin.version, "sha256": s.pin.digest,
                    "source": format!("vendor/{}", s.pin.file()),
                    "dependencies": s.children.iter().map(|p| &p.name).collect::<Vec<_>>(),
                })
            })
            .collect()
    }

    pub(super) fn tree(&self, roots: &[Pin], out: &mut Vec<String>) {
        let mut shown = HashSet::new();
        let mut stack = roots.iter().rev().map(|p| (p, 1)).collect::<Vec<_>>();
        while let Some((pin, depth)) = stack.pop() {
            let key = pin.name.to_ascii_lowercase();
            let fresh = shown.insert(key.clone());
            let repeat = if fresh { "" } else { " (*)" };
            out.push(format!("{}{}{}", "  ".repeat(depth), pin.label(), repeat));
            if fresh {
                stack.extend(
                    self.nodes[&key]
                        .children
                        .iter()
                        .rev()
                        .map(|p| (p, depth + 1)),
                );
            }
        }
    }
}

struct Resolver<'a> {
    vendor: PathBuf,
    budget: &'a mut u64,
    seen: &'a mut HashSet<PathBuf>,
    active: HashSet<String>,
    graph: Graph,
}

impl Resolver<'_> {
    fn visit(&mut self, pin: &Pin) -> Result<()> {
        let key = pin.name.to_ascii_lowercase();
        if self.active.contains(&key) {
            return Err(format!("cyclic dependency on {}", pin.label()));
        }
        if let Some(first) = self.graph.nodes.get(&key) {
            if first.pin != *pin {
                return Err(format!(
                    "conflicting pins for {} and {}",
                    first.pin.label(),
                    pin.label()
                ));
            }
            return Ok(());
        }
        if self.active.len() >= 128 || self.seen.len() >= 1024 {
            return Err("module count or dependency depth exceeded".into());
        }
        let path = self.vendor.join(pin.file());
        if !regular(&path) {
            return Err(format!(
                "missing or invalid package source {}",
                path.display()
            ));
        }
        let full = fs::canonicalize(&path).map_err(display)?;
        if !full.starts_with(&self.vendor) || !self.seen.insert(full) {
            return Err(format!(
                "invalid or duplicate package path {}",
                path.display()
            ));
        }
        let raw = inputs::text(&path, self.budget)?.replace("\r\n", "\n");
        if checksum(&raw) != pin.digest {
            return Err(format!(
                "checksum mismatch for {} in {}",
                pin.label(),
                path.display()
            ));
        }
        let mut body = raw.clone();
        let name = inputs::utf8(&path)?;
        let mut plan = Plan::default();
        let requires = header::extract(&name, &mut body, true, &mut plan)?;
        if !requires.is_empty() || plan.declared {
            return Err(format!(
                "{name}: a package snapshot cannot require files or declare a build"
            ));
        }
        self.graph.files.push((name, body));
        self.active.insert(key.clone());
        for child in &plan.dependencies {
            self.visit(child)?;
        }
        self.active.remove(&key);
        self.graph.nodes.insert(
            key,
            Snapshot {
                pin: pin.clone(),
                raw,
                children: plan.dependencies,
            },
        );
        Ok(())
    }
}

fn snapshot(path: &str) -> Result<(Snapshot, Graph)> {
    let mut o = Options::new("check");
    o.inputs.push(path.into());
    inputs::discover(&mut o)?;
    let mut plan = Plan::default();
    let sources = inputs::read(&mut o, &mut plan)?;
    let name = plan
        .name
        .ok_or("a source dependency needs a package name")?;
    package_name(&name)?;
    let version = plan
        .version
        .ok_or("a source dependency needs a version in sator.sator")?;
    if plan.verify
        || !plan.links.is_empty()
        || !plan.contracts.is_empty()
        || plan
            .products
            .iter()
            .any(|p| matches!(p, Product::Proof | Product::Antt | Product::Certificate))
    {
        return Err(
            "a source dependency cannot discard native links or verification requirements".into(),
        );
    }
    let mut raw = String::new();
    for pin in &plan.dependencies {
        raw.push_str(&pin.line());
        raw.push('\n');
    }
    let mut body = String::new();
    for (_, source) in &sources.local {
        body.push_str(&source.replace("\r\n", "\n"));
        body.push('\n');
    }
    if body
        .lines()
        .any(|l| l.split_whitespace().next() == Some("extern"))
    {
        return Err("source dependencies cannot declare foreign symbols".into());
    }
    raw.push_str(&body);
    let pin = Pin {
        name,
        version,
        digest: checksum(&raw),
    };
    // Check the exact combined unit before publishing, including its transitive imports.
    let mut files = sources.local;
    let mut packages = sources.packages;
    let local = files.len();
    files.append(&mut packages.files);
    if local > 1 {
        // A declaration cannot start in one module and end in another.
        compile(o.clone(), &files, &mut Session::default())?;
    }
    files.splice(..local, [(pin.file(), body)]);
    compile(o, &files, &mut Session::default())?;
    Ok((
        Snapshot {
            pin,
            raw,
            children: plan.dependencies,
        },
        packages,
    ))
}

impl Snapshot {
    fn publish(&self, vendor: &Path) -> Result<()> {
        let file = vendor.join(self.pin.file());
        if inputs::present(&file)? {
            let mut budget = 16 * 1024 * 1024;
            if regular(&file) && inputs::text(&file, &mut budget)?.replace("\r\n", "\n") == self.raw
            {
                return Ok(());
            }
            return Err(format!("refusing to overwrite {}", file.display()));
        }
        // No reader can see a partial snapshot even when writing fails.
        let staging = vendor.join(format!(
            ".snapshot-{}-{}",
            self.pin.digest,
            std::process::id()
        ));
        let mut writer = fs::File::create_new(&staging).map_err(display)?;
        let result = writer.write_all(self.raw.as_bytes()).and_then(|()| {
            drop(writer);
            fs::hard_link(&staging, &file)
        });
        let _ = fs::remove_file(staging);
        result.map_err(|e| format!("cannot publish {} ({e})", file.display()))
    }
}

pub(super) fn edit(dir: &Path, add: bool, argument: &str) -> Result<String> {
    let path = dir.join("sator.sator");
    if !regular(&path) {
        return Err(format!("expected a regular manifest at {}", path.display()));
    }
    let mut budget = 16 * 1024 * 1024;
    let original = inputs::text(&path, &mut budget)?;
    let mut plan = Plan::default();
    let mut body = original.clone();
    header::extract(&inputs::utf8(&path)?, &mut body, true, &mut plan)?;
    if !plan.declared || body.lines().any(|l| !header::line_content(l).is_empty()) {
        return Err("expected a manifest with one build block and no definitions".into());
    }
    let imported = if add { Some(snapshot(argument)?) } else { None };
    let name = imported.as_ref().map_or(argument, |(s, _)| &s.pin.name);
    package_name(name)?;
    if add
        && plan
            .name
            .as_ref()
            .is_some_and(|n| n.eq_ignore_ascii_case(name))
    {
        return Err(format!("cyclic dependency on {name}"));
    }
    let mut next = String::new();
    let mut found = false;
    for raw in original.split_inclusive('\n') {
        let code = header::line_content(raw);
        if let Some(("dependency", value)) = code.split_once(char::is_whitespace) {
            let pin = Pin::parse(value.trim())?;
            if pin.name.eq_ignore_ascii_case(name) {
                found = true;
                if let Some((source, _)) = &imported {
                    // Preserve ordering, comments and the local line ending on updates.
                    if source.pin == pin {
                        next.push_str(raw);
                    } else {
                        next.push_str(&raw.replacen(code, &source.pin.line(), 1));
                    }
                }
                continue;
            }
        }
        next.push_str(raw);
    }
    let message = if let Some((source, packages)) = &imported {
        let vendor = dir.join("vendor");
        publish::directory(&vendor)?;
        for dep in packages.nodes.values().chain([source]) {
            dep.publish(&vendor)?;
        }
        if !found {
            let newline = if original.contains("\r\n") {
                "\r\n"
            } else {
                "\n"
            };
            if !next.ends_with('\n') {
                next.push_str(newline);
            }
            next.push_str(&source.pin.line());
            next.push_str(newline);
        }
        inputs::validate_manifest(&path, &next)?;
        format!("added {}", source.pin.label())
    } else if found {
        format!("removed {name}")
    } else {
        return Err(format!("no direct dependency named {name}"));
    };
    if original != next {
        replace(&path, &original, &next)?;
    }
    Ok(message)
}

// Cooperating editors reserve the same staging file. Never truncate the
// current manifest, and check for unrelated edits before the rename.
fn replace(path: &Path, original: &str, next: &str) -> Result<()> {
    let permissions = fs::metadata(path).map_err(display)?.permissions();
    if permissions.readonly() {
        return Err(format!("read-only manifest {}", path.display()));
    }
    let tmp = path.with_file_name(".sator.sator.new");
    let mut file = fs::File::create_new(&tmp).map_err(|e| format!("{} ({e})", tmp.display()))?;
    let result = (|| {
        file.write_all(next.as_bytes()).map_err(display)?;
        file.set_permissions(permissions).map_err(display)?;
        drop(file);
        let mut budget = 16 * 1024 * 1024;
        if !regular(path) || inputs::text(path, &mut budget)? != original {
            return Err(format!("manifest changed during edit: {}", path.display()));
        }
        fs::rename(&tmp, path).map_err(display)
    })();
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}

pub(super) fn identity(dir: &Path) -> Result<(String, String, String)> {
    let (source, _) = snapshot(&inputs::utf8(dir)?)?;
    Ok((source.pin.name, source.pin.version, source.pin.digest))
}
