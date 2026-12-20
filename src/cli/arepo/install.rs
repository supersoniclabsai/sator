//! Installation uses the build publisher's lock and staging area on the
//! destination filesystem. A receipt describes only the installed binary.
use super::commands::package_name;
use super::publish::{self, display, read_record, regular, Batch, Owner};
use super::{header, inputs, Result};
use sha2::{Digest, Sha256};
use std::env::{self, consts::EXE_SUFFIX};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

fn home(root: Option<&str>) -> Result<PathBuf> {
    root.map(PathBuf::from)
        .or_else(|| {
            env::var_os("SATOR_HOME")
                .filter(|p| !p.is_empty())
                .map(PathBuf::from)
        })
        .or_else(|| env::home_dir().map(|p| p.join(".sator")))
        .ok_or_else(|| "set SATOR_HOME or use --root DIR".into())
}

pub(super) struct Destination {
    home: PathBuf,
    force: bool,
}

impl Destination {
    pub(super) fn new(root: Option<&str>, force: bool) -> Result<Self> {
        Ok(Self {
            home: home(root)?,
            force,
        })
    }

    pub(super) fn batch(self, name: &str, version: Option<&str>) -> Result<Batch> {
        package_name(name)?;
        fs::create_dir_all(&self.home).map_err(display)?;
        let record = Record {
            version: version.unwrap_or_default().into(),
            force: self.force,
        };
        Batch::open(self.home.join("bin"), Owner::Install(record))
    }
}

pub(super) struct Record {
    version: String,
    pub(super) force: bool,
}

impl Record {
    pub(super) fn stamp(&self, path: &Path) -> Result<String> {
        let leaf = path
            .file_name()
            .and_then(|f| f.to_str())
            .ok_or("invalid executable name")?;
        let mut hash = Sha256::new();
        let mut file = fs::File::open(path).map_err(display)?;
        let mut buffer = [0; 16384];
        loop {
            let n = file.read(&mut buffer).map_err(display)?;
            if n == 0 {
                break;
            }
            hash.update(&buffer[..n]);
        }
        Ok(format!(
            "{}\n{leaf}\n{}\n",
            self.version,
            super::digest(hash)
        ))
    }
}

pub(super) fn verify(path: &Path, data: &str) -> Result<String> {
    let version = data.lines().next().ok_or("invalid install record")?;
    if !version.is_empty() {
        header::version(version)?;
    }
    let record = Record {
        version: version.into(),
        force: false,
    };
    if !regular(path) || record.stamp(path)? != data {
        return Err(format!("missing or edited executable {}", path.display()));
    }
    Ok(record.version)
}

pub(super) fn list(root: Option<&str>) -> Result<String> {
    let bin = home(root)?.join("bin");
    let meta = bin.join(".sator");
    if !inputs::present(&meta)? {
        return Ok(String::new());
    }
    let _lock = publish::lock(&bin)?;
    let mut lines = Vec::new();
    for item in fs::read_dir(meta).map_err(display)? {
        let path = item.map_err(display)?.path();
        let suffix = format!("{EXE_SUFFIX}.install");
        let Some(name) = path
            .file_name()
            .and_then(|n| n.to_str())
            .and_then(|n| n.strip_suffix(&suffix))
        else {
            continue;
        };
        package_name(name)?;
        let exe = bin.join(format!("{name}{EXE_SUFFIX}"));
        let version = verify(&exe, &read_record(&path)?)?;
        let label = if version.is_empty() {
            name.to_owned()
        } else {
            format!("{name} v{version}")
        };
        lines.push(format!("{label}  {}", exe.display()));
    }
    lines.sort();
    Ok(lines.join("\n"))
}

pub(super) fn uninstall(root: Option<&str>, name: &str) -> Result<String> {
    package_name(name)?;
    let bin = home(root)?.join("bin");
    let leaf = format!("{name}{EXE_SUFFIX}");
    let record = bin.join(".sator").join(format!("{leaf}.install"));
    if !inputs::present(&record)? {
        return Err(format!("{name} is not installed under {}", bin.display()));
    }
    let _lock = publish::lock(&bin)?;
    let exe = bin.join(&leaf);
    verify(&exe, &read_record(&record)?)?;
    fs::remove_file(&exe).map_err(display)?;
    fs::remove_file(record).map_err(display)?;
    Ok(format!("uninstalled {}", exe.display()))
}
