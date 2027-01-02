//! `cargo xtask verify --check` and `verify-scope`: the pin, the root manifest and the crates
//! agree, every crate and module has answered the scope question, and no Verus runs. The exit
//! status is the verdict (0 agreed, 1 disagreed, 2 could not run).

use std::path::Path;
use std::process::Command;

/// `cargo xtask` from this folder. A main thread has 1 MB of stack on Windows: elsewhere the run
/// gets no more either.
fn xtask() -> Command {
    let mut run = if cfg!(unix) {
        let mut shell = Command::new("sh");
        shell.args(["-c", "ulimit -s 1024 && exec \"$0\" \"$@\""]);
        shell.arg(env!("CARGO_BIN_EXE_xtask"));
        shell
    } else {
        Command::new(env!("CARGO_BIN_EXE_xtask"))
    };
    run.current_dir(Path::new(env!("CARGO_MANIFEST_DIR")));
    run
}

#[test]
fn verify_check_passes_on_this_workspace_and_says_so() -> Result<(), Box<dyn std::error::Error>> {
    let output = xtask().args(["verify", "--check"]).output()?;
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

#[test]
fn verify_scope_passes_on_this_workspace_and_says_so() -> Result<(), Box<dyn std::error::Error>> {
    let output = xtask().args(["verify-scope"]).output()?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stdout}\n{stderr}");
    assert!(stdout.contains("verify-scope: "), "{stdout}");
    Ok(())
}
