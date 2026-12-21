//! `cargo run -p xtask-verus --bin verus-doc -- [-p CRATE]`: `cargo xtask verusdoc` without
//! building xtask (#4122).

use clap::Parser;
use std::process::ExitCode;

/// Build the verified crates' rustdoc with each contract shown, into `target/verusdoc/doc`.
///
/// Exit status: 0 documented, 1 the build failed, 2 usage error or a tool is missing.
#[derive(Parser)]
#[command(name = "verus-doc")]
struct Cli {
    #[command(flatten)]
    args: xtask_verus::DocArgs,
}

fn main() -> ExitCode {
    match xtask_verus::doc::run(&Cli::parse().args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("verusdoc: {error:#}");
            ExitCode::from(2)
        }
    }
}
