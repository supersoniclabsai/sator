use crate::kernel;
use std::fs;
use std::process::Command;
use std::time::SystemTime;

pub(super) fn remove_executable(exe: &std::path::Path) {
    fs::remove_file(exe).unwrap();
    // MSVC can emit a symbol database and import files next to the binary.
    // Keep remove_dir strict so unrelated leftovers still fail the test.
    #[cfg(windows)]
    for extension in ["pdb", "lib", "exp", "exe.lib", "exe.exp"] {
        let sidecar = exe.with_extension(extension);
        if sidecar.try_exists().unwrap() {
            fs::remove_file(sidecar).unwrap();
        }
    }
}

#[test]
fn indexed_writes_preserve_reads_effects_and_first_error() {
    let source = "kernel def advance(x:Mut(U32)):U32
      x[0] = 1
      return 7
    end
    kernel def update(x:Mut(U32)):Unit
      while true
        x[x[0]] = 8
        break
      end
    end
    kernel def row(i:U32):Array(U32)
      return buffer(2,i+1)
    end
    kernel def record(log:Mut(U32), event:U32, value:U32):U32
      log[0] = log[0]*10 + event
      return value
    end
    kernel def main(mode:U32):U32
      x = buffer(2,0)
      x[x[0]] = advance(x)
      value = x[1]
      update(x)
      rows = par_map(2,row)
      if mode == 1
        rows[2][1/0] = 1
      end
      if mode == 2
        rows[2][0] = 1/0
      end
      if mode == 3
        rows[1][1/0] = x[4]
      end
      if mode == 4
        rows[1][2] = 0
      end
      log = buffer(1,0)
      rows[record(log,2,0)][record(log,3,rows[0][0])] = record(log,1,9)
      return (value * 100 + x[1] * 10 + rows[0][1]) * 1000 + log[0]
    end";
    let rust = kernel::parse(&[("index.sator", source)])
        .unwrap()
        .rust("main")
        .unwrap();
    let dir = std::env::temp_dir().join(format!(
        "sator-index-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&dir).unwrap();
    let src = dir.join("index.rs");
    let exe = dir.join(format!("index{}", std::env::consts::EXE_SUFFIX));
    fs::write(&src, rust).unwrap();
    let compiler = std::env::var_os("SATOR_RUSTC")
        .or_else(|| std::env::var_os("RUSTC"))
        .unwrap_or_else(|| "rustc".into());
    let compile = Command::new(compiler)
        .args(["--edition=2021", "-Dwarnings", "-O", "-Cstrip=symbols"])
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        compile.status.success(),
        "{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let run = |mode: &str| {
        Command::new(&exe)
            .env("ROTAS_THREADS", "2")
            .arg(mode)
            .output()
            .unwrap()
    };
    let ok = run("0");
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert_eq!(ok.stdout, b"789123\n");
    for (mode, expected) in [
        ("1", "index out of bounds"),
        ("2", "zero divisor"),
        ("3", "index out of bounds"),
        ("4", "index out of bounds"),
    ] {
        let failure = run(mode);
        assert!(!failure.status.success() && failure.stdout.is_empty());
        let error = String::from_utf8_lossy(&failure.stderr);
        assert!(error.contains(expected), "mode {mode}: {error}");
    }
    fs::remove_file(src).unwrap();
    remove_executable(&exe);
    fs::remove_dir(dir).unwrap();
}
