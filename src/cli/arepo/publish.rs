//! Compile the whole batch first. Publish one completed file at a time
//! inside the root's build directory. Explicit -o keeps exclusive creation.
use super::Result;
use std::fs::{self, File, OpenOptions};
use std::hash::{DefaultHasher, Hasher};
use std::io::{self, Read};
use std::path::{Path, PathBuf};

fn display(error: io::Error) -> String {
    error.to_string()
}
fn directory(path: &Path) -> Result<()> {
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
    replacing: bool,
}

pub(super) struct Batch {
    owner: PathBuf,
    dir: PathBuf,
    stage: PathBuf,
    outputs: Vec<Output>,
    _lock: File,
}

impl Batch {
    pub(super) fn new(root: &str) -> Result<Self> {
        let owner = fs::canonicalize(root).map_err(display)?;
        let dir = Path::new(root)
            .parent()
            .ok_or("missing root directory")?
            .join("build");
        directory(&dir)?;
        let meta = dir.join(".sator");
        directory(&meta)?;
        let lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(meta.join("lock"))
            .map_err(display)?;
        lock.try_lock()
            .map_err(|e| format!("cannot lock build directory ({e})"))?;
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
            _lock: lock,
        })
    }

    pub(super) fn path(&mut self, leaf: &str) -> Result<String> {
        let final_path = self.dir.join(leaf);
        if self.outputs.iter().any(|o| o.final_path == final_path) {
            return Err(format!(
                "two products have destination {}",
                final_path.display()
            ));
        }
        let work = self.stage.join(leaf);
        let path = work
            .to_str()
            .ok_or("expected UTF-8 output path")?
            .to_owned();
        let record = self.dir.join(".sator").join(format!("{leaf}.stamp"));
        let new_record = self.stage.join(format!(".{}.stamp", self.outputs.len()));
        let replacing = match fs::symlink_metadata(&final_path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => false,
            Err(e) => return Err(display(e)),
            Ok(m) => {
                if !m.file_type().is_file()
                    || !fs::symlink_metadata(&record).is_ok_and(|m| m.file_type().is_file())
                    || fs::read_to_string(&record).map_err(display)?
                        != fingerprint(&final_path, &self.owner)?
                {
                    return Err(format!(
                        "refusing to overwrite an untracked or edited file {}",
                        final_path.display()
                    ));
                }
                true
            }
        };
        self.outputs.push(Output {
            final_path,
            work,
            record,
            new_record,
            replacing,
        });
        Ok(path)
    }

    pub(super) fn publish(&self) -> Result<String> {
        for f in &self.outputs {
            let stamp = fingerprint(&f.work, &self.owner)?;
            fs::write(&f.new_record, stamp).map_err(display)?;
        }
        let mut done = Vec::new();
        for f in &self.outputs {
            if f.replacing {
                if !fs::symlink_metadata(&f.final_path)
                    .map_err(display)?
                    .file_type()
                    .is_file()
                    || fs::read_to_string(&f.record).map_err(display)?
                        != fingerprint(&f.final_path, &self.owner)?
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
            done.push(format!("built {}", f.final_path.display()));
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
        let _ = fs::remove_dir(&self.stage);
    }
}
