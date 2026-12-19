use std::{fs, path::PathBuf, process::Command};

pub struct Scratch(pub PathBuf);
impl Scratch {
    pub fn new(label: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("sator-test-{}-{label}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }
    pub fn file(&self, name: &str, data: &str) {
        fs::write(self.0.join(name), data).unwrap();
    }
    pub fn run(&self, cmd: &str, args: &[&str], ok: bool) -> Vec<u8> {
        // Windows resolves a relative executable before applying current_dir.
        // Keep bare tool names (cc, rustc) on PATH.
        let program = match cmd.strip_prefix("./") {
            Some(relative) => self.0.join(relative),
            None => PathBuf::from(cmd),
        };
        let output = Command::new(program)
            .args(args)
            .current_dir(&self.0)
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            ok,
            "{cmd} {args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        output.stdout
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
pub const SATOR: &str = env!("CARGO_BIN_EXE_sator");
