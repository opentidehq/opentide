//! `cargo xtask coverage reasons` on this repository: every reason why a line cannot run reads, and
//! each crate has as many as `xtask/coverage.toml` gives it (docs/internal/test-strength.md).
//!
//! A target of its own, so that a change to any crate's Rust runs it (`WIRING_TESTS` of
//! scripts/ci/changes.py), whether or not xtask is built from that crate.

use std::process::Command;

#[test]
fn the_reasons_why_a_line_cannot_run_hold_on_this_repository() {
    let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(["coverage", "reasons"])
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&output.stdout);
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{said}{errors}");
    assert!(said.starts_with("coverage reasons: "), "{said}{errors}");
}
