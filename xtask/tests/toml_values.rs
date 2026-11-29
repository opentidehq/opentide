//! The repository's own library code passes `cargo xtask check-toml-values`
//! (`src/toml_values.rs`): no use of `toml::Value`, `toml::Table` or
//! `toml::map` outside the listed modules, and no entry without a use. CI
//! runs the command too; this keeps the list honest under `nextest` alone.

use std::path::PathBuf;
use xtask::toml_values::{ALLOWED, check, read_sources};

#[test]
fn the_workspace_passes() -> Result<(), Box<dyn std::error::Error>> {
    let root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/.."));
    let sources = read_sources(&root)?;
    assert!(
        sources.len() > 100,
        "scanned {} files: the layout moved",
        sources.len()
    );
    let report = check(&sources, ALLOWED);
    let messages: Vec<String> = report.violations.iter().map(ToString::to_string).collect();
    assert!(report.passed(), "{}", messages.join("\n"));
    assert!(report.allowed_hits > 0, "the allow-list matched nothing");
    Ok(())
}
