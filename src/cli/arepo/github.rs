//! Explicit tagged imports and releases. Ordinary builds stay offline.
use super::{dependencies, inputs, publish, Result};
use crate::cli::opera::Stage;
use std::{fs, path::Path, process::Command};

fn parse(spec: &str) -> Result<(&str, &str)> {
    let (repo, tag) = spec
        .split_once('@')
        .ok_or("GitHub dependencies require a tag: OWNER/REPO@TAG")?;
    let valid = |s: &str| {
        !s.is_empty()
            && !s.starts_with(['-', '.'])
            && !s.ends_with('.')
            && !s.contains("..")
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
    };
    if !repo
        .split_once('/')
        .is_some_and(|(owner, name)| valid(owner) && valid(name))
        || !tag.split('/').all(valid)
    {
        return Err("expected GitHub OWNER/REPO@TAG".into());
    }
    Ok((repo, tag))
}

fn git(dir: &Path, args: &[&str]) -> Result<String> {
    let mut git = Command::new("git");
    // Preserve the publisher's pre-push checks. Disable hooks in disposable checkouts.
    if args.first() != Some(&"push") {
        git.args(["-c", "core.hooksPath=/dev/null"]);
    }
    let out = git
        .current_dir(dir)
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .env("GIT_TERMINAL_PROMPT", "0")
        .args(["-c", "submodule.recurse=false"])
        .args(args)
        .output()
        .map_err(|e| format!("cannot run git ({e})"))?;
    if !out.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args[0],
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().into())
}

pub(super) fn add(
    project: &Path,
    spec: &str,
    expected: Option<&serde_json::Value>,
) -> Result<String> {
    let (repo, tag) = parse(spec)?;
    let stage = Stage::new()?;
    let dir = stage.0.join("repo");
    fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let result = (|| {
        git(&dir, &["init", "--quiet"])?;
        let url = format!("https://github.com/{repo}.git");
        let url = if let Some(base) = std::env::var_os("SATOR_GITHUB_MIRROR") {
            let base = base.to_str().ok_or("invalid mirror")?.trim_end_matches('/');
            if !base.starts_with("https://") {
                return Err("mirror requires HTTPS".into());
            }
            format!("{base}/{repo}.git")
        } else {
            url
        };
        git(
            &dir,
            &[
                "fetch",
                "--depth=1",
                "--no-tags",
                "--no-recurse-submodules",
                &url,
                &format!("refs/tags/{tag}"),
            ],
        )?;
        let commit = git(&dir, &["rev-parse", "FETCH_HEAD^{commit}"])?;
        git(&dir, &["checkout", "--quiet", "--detach", &commit])?;
        if !publish::regular(&dir.join("sator.sator")) {
            return Err(format!("{repo} needs a regular sator.sator at its root"));
        }
        if let Some(record) = expected {
            let (name, version, digest) = dependencies::identity(&dir)?;
            if record != &entry(&name, &version, repo, &commit, &digest) {
                return Err("index mismatch: check package, tag, commit and checksum".into());
            }
        }
        let report = dependencies::edit(project, true, &inputs::utf8(&dir)?)?;
        Ok(format!("{report} from github:{repo}@{tag} ({commit})"))
    })();
    let _ = fs::remove_dir_all(dir);
    result
}

pub(super) fn release(
    project: &Path,
    repo: &str,
    dry_run: bool,
    index: Option<&Path>,
) -> Result<String> {
    if repo.contains('@') {
        return Err("expected OWNER/REPO".into());
    }
    parse(&format!("{repo}@HEAD"))?;
    if !git(project, &["rev-parse", "--show-prefix"])?.is_empty() {
        return Err("publish from the Git repository root".into());
    }
    let commit = git(project, &["rev-parse", "--verify", "HEAD^{commit}"])?;
    if !git(
        project,
        &["status", "--porcelain", "--untracked-files=normal"],
    )?
    .is_empty()
    {
        return Err("commit or set aside local changes before publishing".into());
    }
    // Validate only tracked files, including vendor snapshots, exactly as consumers see them.
    let stage = Stage::new()?;
    let dir = stage.0.join("release");
    fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let result = (|| {
        let root = fs::canonicalize(project).map_err(|e| e.to_string())?;
        git(&dir, &["init", "--quiet"])?;
        git(
            &dir,
            &[
                "fetch",
                "--depth=1",
                "--no-tags",
                "--no-recurse-submodules",
                &inputs::utf8(&root)?,
                &commit,
            ],
        )?;
        git(&dir, &["checkout", "--quiet", "--detach", &commit])?;
        if !publish::regular(&dir.join("sator.sator")) {
            return Err("commit a regular sator.sator at the repository root".into());
        }
        let (name, version, digest) = dependencies::identity(&dir)?;
        let tag = format!("v{version}");
        let record = entry(&name, &version, repo, &commit, &digest);
        let mut pending = None;
        if let Some(index) = index {
            let path = index_path(index, &name, &version)?;
            if inputs::present(&path)? {
                if read_entry(&path)? != record {
                    return Err(format!("conflicting index entry {}", path.display()));
                }
            } else {
                pending = Some(path)
            }
        }
        let url = format!("https://github.com/{repo}.git");
        let target = format!("{repo}@{tag} ({commit})");
        if dry_run {
            return Ok(format!("would publish {target}"));
        }
        git(
            project,
            &[
                "push",
                "--no-follow-tags",
                "--recurse-submodules=no",
                &url,
                &format!("{commit}:refs/tags/{tag}"),
            ],
        )?;
        if let Some(path) = pending {
            use std::io::Write;
            let write = || -> std::io::Result<()> {
                fs::create_dir_all(path.parent().unwrap())?;
                let mut file = fs::File::create_new(&path)?;
                writeln!(file, "{record:#}")
            };
            write().map_err(|e| {
                format!(
                    "tag published, index write failed at {} ({e})",
                    path.display()
                )
            })?;
        }
        Ok(format!(
            "published {target}\nsator add --github {repo}@{tag}"
        ))
    })();
    let _ = fs::remove_dir_all(dir);
    result
}

fn entry(name: &str, version: &str, repo: &str, commit: &str, digest: &str) -> serde_json::Value {
    serde_json::json!({"name":name,"version":version,"github":repo,"tag":format!("v{version}"),"commit":commit,"sha256":digest})
}

fn index_path(index: &Path, name: &str, version: &str) -> Result<std::path::PathBuf> {
    super::commands::package_name(name)?;
    super::header::version(version)?;
    let mut path = index.to_owned();
    for part in ["v1", &name.to_ascii_lowercase()] {
        path.push(part);
        if inputs::present(&path)? && !fs::symlink_metadata(&path).is_ok_and(|m| m.is_dir()) {
            return Err(format!("invalid index directory {}", path.display()));
        }
    }
    Ok(path.join(format!("{version}.json")))
}

fn read_entry(path: &Path) -> Result<serde_json::Value> {
    if !publish::regular(path) {
        return Err(format!("expected index file {}", path.display()));
    }
    serde_json::from_str(&inputs::text(path, &mut 16384)?).map_err(|e| e.to_string())
}

pub(super) fn indexed(project: &Path, index: &Path, id: &str) -> Result<String> {
    let (name, version) = id.split_once('@').ok_or("expected NAME@VERSION")?;
    let record = read_entry(&index_path(index, name, version)?)?;
    let repo = record["github"].as_str().ok_or("missing github field")?;
    if repo.contains('@')
        || record["name"] != name
        || record["version"] != version
        || record["tag"] != format!("v{version}")
    {
        return Err("invalid index identity".into());
    }
    add(project, &format!("{repo}@v{version}"), Some(&record))
}
