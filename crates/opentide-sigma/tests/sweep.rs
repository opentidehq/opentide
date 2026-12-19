//! A by-hand sweep: every `.yml`/`.yaml`/`.sigma` file under `$SIGMA_SWEEP_DIR` must parse without a
//! syntax error and round-trip byte for byte. The repository carries no Sigma rules (the corpus is a
//! later step), so the test is ignored and reads its directory from the environment:
//!
//! ```text
//! SIGMA_SWEEP_DIR=/path/to/sigma cargo test -p opentide-sigma --test sweep -- --ignored --nocapture
//! ```

use std::path::{Path, PathBuf};

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect(&path, out);
        } else if matches!(
            path.extension().and_then(|e| e.to_str()),
            Some("yml" | "yaml" | "sigma")
        ) {
            out.push(path);
        }
    }
}

#[test]
#[ignore = "reads the Sigma rules at $SIGMA_SWEEP_DIR; run by hand"]
fn every_rule_parses() {
    let Ok(dir) = std::env::var("SIGMA_SWEEP_DIR") else {
        eprintln!("SIGMA_SWEEP_DIR is not set; nothing swept");
        return;
    };
    let mut files = Vec::new();
    collect(Path::new(&dir), &mut files);
    files.sort();
    let (mut parsed, mut failed) = (0usize, Vec::new());
    for path in &files {
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        let (rebuilt, errors) = opentide_sigma::debug_roundtrip(&text);
        if rebuilt != text {
            failed.push(format!("{}: tree does not round-trip", path.display()));
        } else if errors > 0 {
            let first = opentide_sigma::debug_errors(&text);
            failed.push(format!(
                "{}: {}",
                path.display(),
                first.first().map_or(String::new(), |e| format!(
                    "{} at {:?}",
                    e.message,
                    e.gap.end()
                ))
            ));
        } else {
            parsed += 1;
        }
    }
    eprintln!(
        "swept {} files: {parsed} parsed, {} with errors",
        files.len(),
        failed.len()
    );
    for line in &failed {
        eprintln!("  {line}");
    }
    assert!(failed.is_empty(), "{} files failed", failed.len());
}
