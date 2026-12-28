//! The probes in `crates/testdata/oracles/spl/` without Splunk: each is a valid
//! detection form, so ours reports no error on it, and each `.broken.` twin is one
//! Splunk refuses, by a code its comparison counts (`REJECT` in
//! `scripts/engine/oracles/oracle.py`). The nightly's oracle job checks the same
//! files against Splunk (`scripts/engine/oracles/README.md`).

use std::fs;
use std::path::PathBuf;

use opentide_core::{Severity, codes};
use opentide_spl::analyze;

#[test]
fn spl_probes_are_taken_and_broken_twins_are_refused() {
    let refusals = [
        codes::SPL_PARSE_ERROR,
        codes::SPL_UNKNOWN_COMMAND,
        codes::SPL_COMMAND_ARGUMENTS,
        codes::SPL_TYPE_MISMATCH,
    ];
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/oracles/spl");
    let mut paths: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("crates/testdata/oracles/spl")
        .map(|entry| entry.expect("entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "spl"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty());
    let mut failures = Vec::new();
    for path in &paths {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let source = fs::read_to_string(path).expect("probe");
        let diagnostics = analyze(&source).diagnostics;
        if name.contains(".broken.") {
            if !diagnostics
                .iter()
                .any(|d| refusals.contains(&d.code.as_str()))
            {
                failures.push(format!("{name}: the comparison counts no refusal"));
            }
        } else {
            for d in diagnostics.iter().filter(|d| d.severity == Severity::Error) {
                failures.push(format!("{name}: {} {}", d.code, d.message));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
