//! `cargo run -p xtask-verus -- [ARGS]`: `cargo xtask verify` without
//! building xtask (#2716). CI's proof job runs it.

use clap::Parser;
use std::process::ExitCode;

/// Prove the verified crates with Verus: the pin, the crates and the Verus it
/// runs are in xtask/verus.toml (#2588). The same command as `cargo xtask
/// verify`.
///
/// Exit status: 0 every proof holds, 1 a proof failed, the pin disagrees or a
/// crate is past its budget, 2 usage error or Verus could not run.
#[derive(Parser)]
#[command(name = "xtask-verus")]
struct Cli {
    #[command(flatten)]
    args: xtask_verus::VerifyArgs,
}

fn main() -> ExitCode {
    match xtask_verus::run(&Cli::parse().args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("xtask verify: {error:#}");
            ExitCode::from(2)
        }
    }
}
