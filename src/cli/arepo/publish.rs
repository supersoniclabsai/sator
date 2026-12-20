//! Compile the whole batch first. Publish one completed file at a time
//! inside the root's build directory. Explicit -o keeps exclusive creation.
use super::{inputs, install, Result};
use std::fs::{self, File, OpenOptions};
use std::hash::{DefaultHasher, Hasher};
use std::io::{self, Read};
use std::path::{Path, PathBuf};

pub(super) fn display(error: io::Error) -> String {
    error.to_string()
}
pub(super) fn directory(path: &Path) -> Result<()> {
    match fs::create_dir(path) {
        Ok(()) => Ok(()),
        Err(e)
            if e.kind() == io::ErrorKind::AlreadyExists
                && fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_dir()) =>
        {
            Ok(())
        }
        Err(e) => Err(format!("cannot create directory {} ({e})", path.display())),
    }
}

pub(super) fn lock(dir: &Path) -> Result<File> {
    directory(dir)?;
    let meta = dir.join(".sator");
    directory(&meta)?;
    let path = meta.join("lock");
    if inputs::present(&path)? && !regular(&path) {
        return Err(format!(
            "expected a regular lock file at {}",
            path.display()
        ));
    }
    let lock = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)
        .map_err(display)?;
    lock.try_lock()
        .map_err(|e| format!("cannot lock {} ({e})", dir.display()))?;
    Ok(lock)
}

pub(super) fn regular(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_file())
}

pub(super) fn read_record(path: &Path) -> Result<String> {
    if !fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_file() && m.len() <= 1024) {
        return Err(format!(
            "missing or invalid ownership record {}",
            path.display()
        ));
    }
    fs::read_to_string(path).map_err(display)
}

/// Guard against accidental edits. This is a local ownership record, never
/// used to decide whether a program or an external object is trustworthy.
fn fingerprint(path: &Path, owner: &Path) -> Result<String> {
    let mut hash = DefaultHasher::new();
    hash.write(owner.as_os_str().as_encoded_bytes());
    hash.write_u8(0);
    let mut f = File::open(path).map_err(display)?;
    let mut buffer = [0; 16384];
    loop {
        let n = f.read(&mut buffer).map_err(display)?;
        if n == 0 {
            break;
        }
        hash.write(&buffer[..n]);
    }
    Ok(format!("{:016x}\n", hash.finish()))
}

struct Output {
    final_path: PathBuf,
    work: PathBuf,
    record: PathBuf,
    new_record: PathBuf,
    previous: Option<String>,
}

pub(super) enum Owner {
    Build(PathBuf),
    Install(install::Record),
}

impl Owner {
    fn stamp(&self, path: &Path) -> Result<String> {
        match self {
            Self::Build(owner) => fingerprint(path, owner),
            Self::Install(record) => record.stamp(path),
        }
    }

    fn matches(&self, path: &Path, data: &str) -> Result<bool> {
        if !regular(path) {
            return Ok(false);
        }
        match self {
            Self::Build(owner) => Ok(fingerprint(path, owner)? == data),
            Self::Install(_) => Ok(install::verify(path, data).is_ok()),
        }
    }
}

pub(super) struct Batch {
    owner: Owner,
    dir: PathBuf,
    stage: PathBuf,
    outputs: Vec<Output>,
    temporary: Vec<PathBuf>,
    _lock: File,
}

impl Batch {
    pub(super) fn new(root: &str) -> Result<Self> {
        let owner = fs::canonicalize(root).map_err(display)?;
        let dir = Path::new(root)
            .parent()
            .ok_or("missing root directory")?
            .join("build");
        Self::open(dir, Owner::Build(owner))
    }

    pub(super) fn open(dir: PathBuf, owner: Owner) -> Result<Self> {
        let lock = lock(&dir)?;
        let meta = dir.join(".sator");
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos();
        let stage = meta.join(format!("stage-{}-{nonce}", std::process::id()));
        fs::create_dir(&stage).map_err(display)?;
        Ok(Self {
            owner,
            dir,
            stage,
            outputs: Vec::new(),
            temporary: Vec::new(),
            _lock: lock,
        })
    }

    pub(super) fn path(&mut self, leaf: &str, binary: bool) -> Result<String> {
        let final_path = self.dir.join(leaf);
        let work = self.stage.join(leaf);
        if self.outputs.iter().any(|o| o.final_path == final_path) || self.temporary.contains(&work)
        {
            return Err(format!(
                "two products have destination {}",
                final_path.display()
            ));
        }
        let path = inputs::utf8(&work)?;
        let suffix = match &self.owner {
            Owner::Install(_) if !binary => {
                // Still compile and check every product before installing the command.
                self.temporary.push(work);
                return Ok(path);
            }
            Owner::Install(_) => "install",
            Owner::Build(_) => "stamp",
        };
        let record = self.dir.join(".sator").join(format!("{leaf}.{suffix}"));
        let new_record = self.stage.join(format!(".{}.stamp", self.outputs.len()));
        let previous = if inputs::present(&final_path)? {
            let data = read_record(&record).unwrap_or_default();
            if data.is_empty() || !self.owner.matches(&final_path, &data)? {
                return Err(format!(
                    "refusing to overwrite an untracked or edited file {}",
                    final_path.display()
                ));
            }
            if matches!(&self.owner, Owner::Install(r) if !r.force) {
                return Err(format!(
                    "{leaf} is already installed. Use --force to replace it"
                ));
            }
            Some(data)
        } else {
            if inputs::present(&record)? && !regular(&record) {
                return Err(format!("invalid ownership record {}", record.display()));
            }
            None
        };
        self.outputs.push(Output {
            final_path,
            work,
            record,
            new_record,
            previous,
        });
        Ok(path)
    }

    pub(super) fn publish(&self) -> Result<String> {
        for f in &self.outputs {
            let stamp = self.owner.stamp(&f.work)?;
            crate::cli::write_file(&inputs::utf8(&f.new_record)?, stamp.as_bytes(), false)?;
        }
        let mut done = Vec::new();
        for f in &self.outputs {
            if let Some(previous) = &f.previous {
                if read_record(&f.record)? != *previous
                    || !self.owner.matches(&f.final_path, previous)?
                {
                    return Err(format!(
                        "file changed during build: {}",
                        f.final_path.display()
                    ));
                }
                fs::rename(&f.work, &f.final_path).map_err(display)?;
            } else {
                // A competing creator cannot be overwritten by this operation.
                fs::hard_link(&f.work, &f.final_path)
                    .map_err(|e| format!("cannot publish {} ({e})", f.final_path.display()))?;
            }
            fs::rename(&f.new_record, &f.record).map_err(display)?;
            let action = match self.owner {
                Owner::Install(_) => "installed",
                Owner::Build(_) => "built",
            };
            done.push(format!("{action} {}", f.final_path.display()));
        }
        Ok(done.join("\n"))
    }
}

impl Drop for Batch {
    fn drop(&mut self) {
        for f in &self.outputs {
            let _ = fs::remove_file(&f.work);
            let _ = fs::remove_file(&f.new_record);
        }
        for file in &self.temporary {
            let _ = fs::remove_file(file);
        }
        let _ = fs::remove_dir(&self.stage);
    }
}

/// Never remove the whole directory. An adjacent project can use it too.
pub(super) fn clean(input: &str) -> Result<String> {
    let source = Path::new(input);
    if !source.is_file() {
        return Err(format!("expected a project source at {input}"));
    }
    let dir = source
        .parent()
        .ok_or("missing project directory")?
        .join("build");
    let meta = dir.join(".sator");
    let mut count = 0;
    if inputs::present(&meta)? {
        let _lock = lock(&dir)?;
        let owner = Owner::Build(fs::canonicalize(source).map_err(display)?);
        for entry in fs::read_dir(&meta).map_err(display)? {
            let record = entry.map_err(display)?.path();
            let Some(leaf) = record
                .file_name()
                .and_then(|s| s.to_str())
                .and_then(|s| s.strip_suffix(".stamp"))
            else {
                continue;
            };
            let file = dir.join(leaf);
            if super::basename("", Some(leaf)).is_err() || !regular(&file) {
                continue;
            }
            let Ok(data) = read_record(&record) else {
                continue;
            };
            if owner.matches(&file, &data)? {
                fs::remove_file(file).map_err(display)?;
                fs::remove_file(record).map_err(display)?;
                count += 1;
            }
        }
    }
    Ok(format!("removed {count} build product(s)"))
}
