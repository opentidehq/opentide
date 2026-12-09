//! `cargo xtask verify --check`: the pin, the root manifest and the crates agree, and no
//! Verus runs. The exit status is the verdict (0 agreed, 1 disagreed, 2 could not run).

use std::path::Path;
use std::process::Command;

#[test]
fn verify_check_passes_on_this_workspace_and_says_so() -> Result<(), Box<dyn std::error::Error>> {
    let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(["verify", "--check"])
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")))
        .output()?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stdout}\n{stderr}");
    assert!(
        stdout.contains("verify: xtask/verus.toml agrees with the workspace (Verus "),
        "{stdout}"
    );
    assert!(!stdout.contains("FAILED"), "{stdout}");
    Ok(())
}
