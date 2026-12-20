//! Synthesize the Verilog bytes checked by TENET. Read the resulting
//! netlist back from disk before comparing it to the original circuit.
//! Neither an HDL path nor a synthesis script is supplied by the source.
//! Defer device library elaboration until hierarchy selects the used cells.
//! The unused SPRAM model has a 16,384-iteration initialization loop.
use super::{fs, Command, Result, Stage};
use crate::cli::write_file;

fn script(entry: &str) -> Result<String> {
    if entry.is_empty()
        || !entry
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return Err("invalid FPGA entry name".into());
    }
    Ok(format!(
        r#"read_verilog input.v
prep -top st_{entry} -flatten
rename st_{entry} gold
design -stash ref
read_verilog input.v
synth_ice40 -top st_{entry}
write_verilog -noattr gates.v
design -reset
read_verilog -defer -DNO_ICE40_DEFAULT_ASSIGNMENTS +/ice40/cells_sim.v
read_verilog gates.v
prep -top st_{entry} -flatten
check -assert
rename st_{entry} gates
design -copy-from ref gold
miter -equiv -flatten gold gates compare
hierarchy -check -top compare
opt_clean
check -assert
sat -verify -prove trigger 0 -show-inputs -show-outputs compare
"#
    ))
}

pub(crate) fn verify(entry: &str, rtl: &str, out: Option<&str>) -> Result<String> {
    let commands = script(entry)?;
    let stage = Stage::new()?;
    fs::write(stage.0.join("input.v"), rtl).map_err(|e| e.to_string())?;
    fs::write(stage.0.join("ice40.ys"), commands).map_err(|e| e.to_string())?;
    let result = Command::new("yosys")
        .current_dir(&stage.0)
        .args(["-s", "ice40.ys"])
        .output()
        .map_err(|e| format!("cannot run Yosys ({e})"))?;
    if !result.status.success() {
        return Err(format!(
            "iCE40 synthesis or equivalence failed ({})\n{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    if !String::from_utf8_lossy(&result.stdout)
        .lines()
        .any(|line| line.trim() == "SAT proof finished - no model found: SUCCESS!")
    {
        return Err("Yosys did not report a successful equivalence proof".into());
    }
    let bytes = fs::read(stage.0.join("gates.v")).map_err(|e| e.to_string())?;
    if bytes.is_empty() {
        return Err("empty iCE40 netlist".into());
    }
    let mut report = format!(
        "Lean checked the scalar certificate for {entry}. Yosys proved iCE40 netlist equivalence."
    );
    if let Some(path) = out {
        report.push('\n');
        report.push_str(&write_file(path, &bytes, false)?);
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fixed_script_uses_checked_symbols_only() {
        for bad in ["", "a;exit", "a\nexit", "a b", "a\\b", "a/b", "\\name"] {
            assert!(script(bad).is_err());
        }
        let s = script("f_2").unwrap();
        assert!(s.contains("synth_ice40 -top st_f_2"));
        assert!(
            s.contains("read_verilog -defer -DNO_ICE40_DEFAULT_ASSIGNMENTS +/ice40/cells_sim.v")
        );
        assert!(s.contains("read_verilog gates.v\nprep -top st_f_2 -flatten"));
        assert!(s.contains("sat -verify -prove trigger 0"));
    }
}
