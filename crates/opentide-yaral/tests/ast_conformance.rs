//! The typed AST of `yaral.ungram` (`src/generated/ast.rs`, written by `cargo xtask codegen`) and
//! its conformance: every tree of the corpus that parses without an error has the shape the
//! `.ungram` states, node by node. What each accessor of the typed AST returns is
//! `ast_accessors.rs`'s.

use opentide_yaral::parse_facts::{conformance, parse_error_count};
use std::path::{Path, PathBuf};

/// Every `.yaral` file under `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "yaral") {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut out,
    );
    out.sort();
    out
}

#[test]
fn every_valid_tree_conforms_to_the_ungram() {
    let files = corpus();
    assert!(files.len() > 200, "{} files", files.len());
    let mut valid = 0;
    for path in files {
        let source = std::fs::read_to_string(&path).unwrap_or_default();
        if parse_error_count(&source) == 0 {
            valid += 1;
            let misfits = conformance(&source);
            assert!(
                misfits.is_empty(),
                "{} does not conform: {misfits:?}",
                path.display()
            );
        }
    }
    assert!(valid > 150, "{valid} valid");
}
