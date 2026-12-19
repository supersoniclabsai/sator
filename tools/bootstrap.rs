#[path = "bootstrap/codegen.rs"]
mod codegen;
use codegen::{generate, source};
use sator::tenet;

fn main() -> Result<(), String> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if !args.is_empty() && args != ["--write"] {
        return Err("expected no arguments or --write".into());
    }
    let p = source()?;
    let proof = tenet::obligations(&p)?;
    if proof.laws() != ["ordered_sound", "masks_sound"] {
        return Err("unexpected bootstrap contract".into());
    }
    proof.verify()?;
    let out = generate(&p, true)?;
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/mir/comparison.rs");
    if args == ["--write"] {
        std::fs::write(file, out).map_err(|e| e.to_string())?;
        println!("TENET checked both laws. Wrote src/mir/comparison.rs");
    } else if std::fs::read_to_string(file).map_err(|e| e.to_string())? != out {
        return Err("bootstrap output differs from src/mir/comparison.rs".into());
    } else {
        println!("TENET checked both laws. Regenerated comparison pass matches byte for byte.");
    }
    Ok(())
}
