//! `cargo run -p xtask-verus --bin verusfmt -- [--check] [FILES]`: `cargo xtask
//! verusfmt` without building xtask (#4122).

use clap::Parser;
use std::process::ExitCode;

/// Format what stays in `verus!` with the pinned verusfmt (`[verusfmt]` of
/// xtask/verus.toml): its `files`, the FILES named, or `--all`.
///
/// Exit status: 0 formatted, 1 a file needs formatting or the list is wrong,
/// 2 usage error or the formatter could not run.
#[derive(Parser)]
#[command(name = "verusfmt")]
struct Cli {
    #[command(flatten)]
    args: xtask_verus::FmtArgs,
}

fn main() -> ExitCode {
    match xtask_verus::fmt::run(&Cli::parse().args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("verusfmt: {error:#}");
            ExitCode::from(2)
        }
    }
}
