//! Compile and inspect one native device image. See proof/GpuImage.lean.
use super::{fs, Command, Result, Stage};

pub(crate) struct Image {
    sm: u8,
    ptx: String,
    bytes: Vec<u8>,
}

fn accepts(sm: u8, data: &[u8]) -> bool {
    data.len() >= 64
        && data.starts_with(b"\x7fELF\x02\x01\x01")
        && data[16..20] == [2, 0, 190, 0]
        && match (data[7], data[8]) {
            (51, 7) => data[48] == sm,
            (65, 8) => data[49] == sm,
            _ => false,
        }
}

impl Image {
    pub(crate) fn assemble(sm: u8, ptx: String) -> Result<Self> {
        let stage = Stage::new()?;
        fs::write(stage.0.join("module.ptx"), &ptx).map_err(|e| e.to_string())?;
        let tool = std::env::var_os("SATOR_PTXAS").unwrap_or_else(|| "ptxas".into());
        let status = Command::new(tool)
            .current_dir(&stage.0)
            .args([
                "-O3",
                "--fmad=false",
                "--allow-expensive-optimizations=true",
            ])
            .arg(format!("-arch=sm_{sm}"))
            .args(["module.ptx", "-o", "module.cubin"])
            .status()
            .map_err(|e| format!("cannot run ptxas ({e})"))?;
        if !status.success() {
            return Err(format!("ptxas failed for sm_{sm} ({status})"));
        }
        let bytes = fs::read(stage.0.join("module.cubin")).map_err(|e| e.to_string())?;
        if !accepts(sm, &bytes) {
            return Err(format!("expected a native CUDA ELF image for sm_{sm}"));
        }
        Ok(Self { sm, ptx, bytes })
    }

    pub(crate) fn matches(&self, sm: u8, ptx: &str) -> bool {
        self.sm == sm && self.ptx == ptx
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

pub(crate) fn disassemble(image: &[u8]) -> Result<String> {
    let stage = Stage::new()?;
    fs::write(stage.0.join("module.cubin"), image).map_err(|e| e.to_string())?;
    let tool = std::env::var_os("SATOR_NVDISASM").unwrap_or_else(|| "nvdisasm".into());
    let output = Command::new(tool)
        .current_dir(&stage.0)
        .args(["-c", "module.cubin"])
        .output()
        .map_err(|e| format!("cannot run nvdisasm ({e})"))?;
    if !output.status.success() {
        return Err(format!(
            "nvdisasm failed ({}) {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let listing = String::from_utf8(output.stdout).map_err(|_| "invalid SASS text")?;
    if !listing.contains(".text.") {
        return Err("nvdisasm did not return a code listing".into());
    }
    Ok(listing)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinguish_native_architecture_from_other_flags() {
        let mut data = [0u8; 64];
        data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        data[16..20].copy_from_slice(&[2, 0, 190, 0]);
        data[48..52].copy_from_slice(&[75, 5, 70, 0]);
        assert!(!accepts(75, &data));
        data[7..9].copy_from_slice(&[51, 7]);
        assert!(accepts(75, &data));
        assert!(!accepts(70, &data));
        data[7..9].copy_from_slice(&[65, 8]);
        assert!(!accepts(75, &data));
        data[48..52].copy_from_slice(&[4, 75, 0, 6]);
        assert!(accepts(75, &data));
        assert!(!accepts(75, &data[..63]));
        for byte in [0, 4, 5, 6, 7, 8, 16, 17, 18, 19, 49] {
            data[byte] ^= 1;
            assert!(!accepts(75, &data));
            data[byte] ^= 1;
        }
    }
}
