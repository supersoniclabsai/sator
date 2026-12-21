//! Toolchain drivers for standalone native code and foreign libraries.
//! Keep command arguments separate. Module text cannot choose search paths,
//! tools, object names or extra linker switches.
use crate::cli::{write_file, Optimization, Options, Result};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
pub(super) mod batch;
pub(super) mod bootstrap;
mod gpu;
pub(super) mod ice40;
pub(super) mod verdict;
pub(super) use gpu::{disassemble, Image};

pub(super) struct Stage(pub(super) PathBuf);
impl Stage {
    pub(super) fn new() -> Result<Self> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::time::SystemTime;
        // On coarse clocks concurrent stages can share a timestamp and PID.
        static SERIAL: AtomicUsize = AtomicUsize::new(0);
        let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
        let nonce = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos();
        let id = std::process::id();
        let path = std::env::temp_dir().join(format!("sator-{id}-{nonce}-{serial}"));
        let dir = fs::DirBuilder::new();
        #[cfg(unix)]
        let dir = {
            use std::os::unix::fs::DirBuilderExt;
            let mut dir = dir;
            dir.mode(0o700);
            dir
        };
        dir.create(&path)
            .map_err(|e| format!("cannot create build directory ({e})"))?;
        Ok(Self(path))
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        for name in [
            "input.mir",
            "output.wasm",
            "rotas.rs",
            "compiler.sator",
            "hardware.v",
            "Verdict.lean",
            "Verdict.olean",
            "Main.lean",
            "input.v",
            "gates.v",
            "ice40.ys",
            "module.c",
            "module.o",
            "module.ptx",
            "module.cubin",
            "module.dll.a",
            "program.exe.a",
            "module.so",
            "module.dll",
            "module.dylib",
            "exports.map",
            "main.rs",
            "main.cpp",
            "program",
            "program.exe",
            "program.pdb",
            "program.lib",
            "program.exp",
        ] {
            let _ = fs::remove_file(self.0.join(name));
        }
        let _ = fs::remove_dir_all(self.0.join("review"));
        let _ = fs::remove_dir(&self.0);
    }
}

pub(super) fn standalone(o: &Options, source: &str, cuda: bool) -> Result<String> {
    let mut text = standalone_output(o, source, cuda, false)?;
    // Scalar consumers compare the value with a decimal word or a byte count.
    if o.command == "run" {
        text.truncate(text.trim_end().len());
    }
    Ok(text)
}

/// A checked program owns the format of its output, including empty
/// records and binary payloads. Run the child only after the proof passed.
pub(super) fn checked_output(o: &Options, source: &str) -> Result<String> {
    standalone_output(o, source, false, true)
}

fn standalone_output(o: &Options, source: &str, cuda: bool, checked: bool) -> Result<String> {
    if o.command == "rust" || o.command == "cuda" {
        return crate::cli::output(o, source.into());
    }
    if o.command != "run" && o.command != "build" {
        return Err("expected build or run".into());
    }
    if o.command == "build" {
        let path = o.output.as_deref().ok_or("build needs -o output")?;
        if Path::new(path).exists() {
            return Err(format!("output already exists: {path}"));
        }
        let program = prepare(o, source, cuda)?;
        let bytes = fs::read(&program.path).map_err(|e| e.to_string())?;
        return write_file(path, &bytes, true);
    }
    run_host(&prepare(o, source, cuda)?, o, checked)
}

/// Hold the private compilation directory for the lifetime of this entry.
pub(super) struct Program {
    _stage: Stage,
    path: PathBuf,
}

pub(super) fn prepare(o: &Options, source: &str, cuda: bool) -> Result<Program> {
    let mut windows = cfg!(windows);
    let mut triple = None;
    match o.target.as_deref() {
        None | Some("host") => {}
        Some("cuda") if cuda => {}
        Some("macos-arm64") if !cuda && host() == "macos-arm64" => {}
        Some("linux-x64") if !cuda => {
            windows = false;
            triple = Some("x86_64-unknown-linux-gnu");
        }
        Some("windows-x64") if !cuda => {
            windows = true;
            triple = Some(if cfg!(all(windows, target_env = "msvc")) {
                "x86_64-pc-windows-msvc"
            } else {
                "x86_64-pc-windows-gnu"
            });
        }
        _ => return Err("unsupported standalone target".into()),
    }
    let stage = Stage::new()?;
    let src = stage.0.join(if cuda { "main.cpp" } else { "main.rs" });
    let dst = stage
        .0
        .join(if windows { "program.exe" } else { "program" });
    fs::write(&src, source).map_err(|e| e.to_string())?;
    let tool = if cuda {
        std::env::var_os("SATOR_CXX").unwrap_or_else(|| "g++".into())
    } else {
        std::env::var_os("SATOR_RUSTC").unwrap_or_else(|| "rustc".into())
    };
    let mut cmd = Command::new(&tool);
    if cuda {
        cmd.args(["-O3", "-std=c++17", "-ffp-contract=off", "-fno-fast-math"]);
        if o.level() >= Optimization::O2 {
            cmd.arg("-funroll-loops");
        }
        if o.level() == Optimization::O3 {
            cmd.arg("-flto");
        }
        cmd.arg("-I").arg(cuda_root().join("include"));
        cmd.arg("-L")
            .arg(cuda_root().join(if windows { "lib/x64" } else { "lib64/stubs" }));
    } else {
        cmd.args([
            "--edition=2021",
            "-Dwarnings",
            "-Cstrip=symbols",
            "-Ccodegen-units=1",
        ]);
        if let Some(t) = triple {
            cmd.arg("--target").arg(t);
        }
        if !o.no_opt() {
            cmd.arg("-O");
        }
        match o.level() {
            Optimization::O2 => cmd.arg("-Clto=thin"),
            Optimization::O3 => cmd.arg("-Clto=fat"),
            _ => &mut cmd,
        };
    }
    cmd.arg(src);
    if cuda {
        cmd.arg("-lcuda");
    }
    let status = cmd
        .arg("-o")
        .arg(&dst)
        .status()
        .map_err(|e| format!("cannot run {} ({e})", tool.to_string_lossy()))?;
    if !status.success() {
        return Err(format!("standalone compilation failed ({status})"));
    }
    Ok(Program {
        _stage: stage,
        path: dst,
    })
}

pub(super) fn run_host(program: &Program, o: &Options, checked: bool) -> Result<String> {
    let mut run = Command::new(&program.path);
    run.args(&o.args);
    // Word arrays and raw checked procedures own stdout. Let the child
    // write bytes directly, including an empty stream or a final newline.
    if o.word_output || (checked && o.args == ["--raw"]) {
        let status = run.status().map_err(|e| e.to_string())?;
        if !status.success() {
            let kind = if checked {
                "checked procedure"
            } else {
                "kernel"
            };
            return Err(format!("{kind} failed ({status})"));
        }
        return Ok(String::new());
    }
    if checked {
        run.stderr(std::process::Stdio::inherit());
    }
    let result = run.output().map_err(|e| e.to_string())?;
    if !result.status.success() {
        return Err(format!(
            "kernel failed ({}) {}",
            result.status,
            String::from_utf8_lossy(&result.stderr).trim()
        ));
    }
    String::from_utf8(result.stdout).map_err(|_| "bad numeric output".into())
}

fn host() -> &'static str {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("windows", "x86_64") => "windows-x64",
        ("linux", "x86_64") => "linux-x64",
        ("macos", "x86_64") => "macos-x64",
        ("macos", "aarch64") => "macos-arm64",
        _ => "host",
    }
}

pub(super) fn target(o: &Options) -> &str {
    match o.target.as_deref() {
        Some("host") | None => host(),
        Some(target) => target,
    }
}

pub(super) fn object(o: &Options, f: &crate::ir::Function) -> Result<String> {
    if matches!(target(o), "linux-x64" | "windows-x64") && f.params.len() + f.body.len() <= 1008 {
        let path = o.output.as_deref().ok_or("obj needs -o output")?;
        let registers = !o.no_opt();
        let bytes = if target(o) == "windows-x64" {
            crate::native::coff_object(f, registers)?
        } else {
            crate::native::elf_object(f, registers)?
        };
        return write_file(path, &bytes, false);
    }
    artifact(o, &crate::emit::object_source(f)?)
}

pub(super) fn artifact(o: &Options, c: &str) -> Result<String> {
    compile_c(o, c, false)
}

pub(super) fn gpu_artifact(o: &Options, source: &str) -> Result<String> {
    if !matches!(host(), "windows-x64" | "linux-x64") {
        return Err("a CUDA host library requires Linux or Windows x64".into());
    }
    compile_c(o, source, true)
}

fn cuda_root() -> PathBuf {
    std::env::var_os("CUDA_HOME")
        .or_else(|| std::env::var_os("CUDA_PATH"))
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/usr/local/cuda"))
}

fn compile_c(o: &Options, c: &str, gpu: bool) -> Result<String> {
    let out = o.output.as_deref().ok_or("expected -o output")?;
    let name = Path::new(out);
    if name.exists() {
        return Err(format!("output already exists: {out}"));
    }
    let ext = name.extension().and_then(|s| s.to_str()).unwrap_or("");
    let host = host();
    let target = if gpu { host } else { target(o) };
    let object = o.command == "obj";
    let exe = o.command == "build";
    let (cc, extension) = match target {
        "windows-x64" => (
            if host == target {
                "gcc"
            } else {
                "x86_64-w64-mingw32-gcc"
            },
            "dll",
        ),
        "linux-x64" => (
            if host == target {
                "cc"
            } else {
                "x86_64-linux-gnu-gcc"
            },
            "so",
        ),
        "macos-arm64" | "macos-x64" => ("clang", "dylib"),
        "host" => ("cc", std::env::consts::DLL_EXTENSION),
        _ => return Err("unsupported native target".into()),
    };
    if !exe && !object && ext != extension {
        return Err(format!("{target} library needs .{extension} output"));
    }
    let stage = Stage::new()?;
    let source = stage.0.join("module.c");
    let binary = stage.0.join(if object {
        "module.o".to_string()
    } else if exe {
        if extension == "dll" {
            "program.exe".into()
        } else {
            "program".into()
        }
    } else {
        format!("module.{extension}")
    });
    fs::write(&source, c).map_err(|e| e.to_string())?;
    let tool = std::env::var_os("SATOR_CC").unwrap_or_else(|| cc.into());
    let mut cmd = Command::new(&tool);
    cmd.current_dir(&stage.0);
    cmd.args([
        "-std=c11",
        if o.no_opt() { "-O0" } else { "-O3" },
        "-ffp-contract=off",
        "-fno-fast-math",
    ]);
    if o.level() >= Optimization::O2 {
        cmd.arg("-funroll-loops");
    }
    if o.level() == Optimization::O3 && !object {
        cmd.arg("-flto");
    }
    if object {
        cmd.arg("-c");
    }
    if extension != "dll" && !exe {
        cmd.arg("-fPIC");
    }
    if extension == "dylib" {
        cmd.arg(if target == "macos-arm64" {
            "--target=arm64-apple-macos11"
        } else {
            "--target=x86_64-apple-macos11"
        });
        if std::env::consts::OS != "macos" && !exe {
            cmd.args(["-ffreestanding", "-fno-stack-protector"]);
            if !object {
                cmd.args(["-nostdlib", "-fuse-ld=lld"]);
            }
        }
    }
    if !object && extension == "dll" {
        cmd.arg("-Wl,--no-insert-timestamp");
    }
    if extension == "dylib" && !object && !exe {
        cmd.arg("-dynamiclib");
        let leaf = name
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or("missing dylib name")?;
        if !leaf
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
        {
            return Err("invalid dylib install name".into());
        }
        cmd.arg(format!("-Wl,-install_name,@rpath/{leaf}"));
    } else if !object && !exe {
        cmd.arg("-shared");
        if extension == "so" && target == "linux-x64" {
            // Resolve the explicitly linked C/Rust definitions locally even
            // if libc exports a symbol of the same name with another ABI.
            let map = stage.0.join("exports.map");
            fs::write(&map, "{ global: st_*; local: *; };").map_err(|e| e.to_string())?;
            cmd.args([
                "-Wl,-z,defs",
                "-Wl,-z,relro,-z,now",
                "-Wl,-z,noexecstack",
                "-Wl,-Bsymbolic-functions",
                "-Xlinker",
                "--version-script",
                "-Xlinker",
            ])
            .arg(&map);
        }
    }
    if gpu {
        cmd.arg("-I").arg(cuda_root().join("include"));
    }
    cmd.arg("module.c");
    for object in &o.links {
        let path = fs::canonicalize(object).map_err(|e| format!("{object} ({e})"))?;
        if !path.is_file()
            || !matches!(
                path.extension().and_then(|e| e.to_str()),
                Some("o" | "obj" | "a" | "lib" | "so" | "dylib")
            )
        {
            return Err("expected a trusted object or library after --link".into());
        }
        cmd.arg(path);
    }
    if gpu && !object {
        if target == "windows-x64" {
            cmd.arg("-L").arg(cuda_root().join("lib/x64"));
        } else {
            // Link-time fallback for build machines without a GPU driver.
            cmd.arg("-L").arg(cuda_root().join("lib64/stubs"));
        }
        cmd.arg("-lcuda");
    }
    let status = cmd
        .arg("-o")
        .arg(&binary)
        .status()
        .map_err(|e| format!("cannot run {} ({e})", tool.to_string_lossy()))?;
    if !status.success() {
        return Err(format!("native compilation failed ({status})"));
    }
    let data = fs::read(binary).map_err(|e| e.to_string())?;
    let valid = match target {
        "linux-x64" => {
            data.starts_with(b"\x7fELF\x02\x01\x01")
                && data.get(18..20) == Some(&[62, 0])
                && match data.get(16..18) {
                    Some([1, 0]) => object,
                    Some([2, 0]) => exe,
                    Some([3, 0]) => !object,
                    _ => false,
                }
        }
        "windows-x64" if object => {
            data.starts_with(&[0x64, 0x86]) && data.get(16..18) == Some(&[0, 0])
        }
        "windows-x64" => {
            let pe = data
                .get(60..64)
                .and_then(|x| x.try_into().ok())
                .map(u32::from_le_bytes)
                .and_then(|at| data.get(at as usize..));
            data.starts_with(b"MZ")
                && pe.is_some_and(|p| {
                    p.starts_with(b"PE\0\0\x64\x86")
                        && p.get(23).is_some_and(|flags| (flags & 0x20 == 0) == exe)
                })
        }
        "macos-x64" | "macos-arm64" => {
            let cpu = if target == "macos-x64" { 7 } else { 12 };
            let kind = if object {
                1
            } else if exe {
                2
            } else {
                6
            };
            data.starts_with(&[0xcf, 0xfa, 0xed, 0xfe, cpu, 0, 0, 1])
                && data.get(12..16) == Some(&[kind, 0, 0, 0])
        }
        _ => !data.is_empty(),
    };
    if !valid {
        return Err("linker returned an unexpected format".into());
    }
    write_file(out, &data, exe)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_counts_and_empty_records_keep_their_output_formats() {
        let o = Options {
            command: "run".into(),
            ..Options::default()
        };
        let count = r#"fn main() { println!("257"); }"#;
        let empty = r#"fn main() { print!("\n\n"); }"#;
        assert_eq!(standalone(&o, count, false).unwrap(), "257");
        assert_eq!(checked_output(&o, empty).unwrap(), "\n\n");
    }
}
