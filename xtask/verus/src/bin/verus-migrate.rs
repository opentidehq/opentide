//! `cargo run -p xtask-verus --bin verus-migrate -- FILE..`: `cargo xtask
//! verus-migrate` without building xtask (#4116).

use clap::Parser;
use std::process::ExitCode;

/// Move the exec code of each file's `verus!` blocks out, into
/// `#[verus_spec]` style; what cannot move stays and is reported.
///
/// Exit status: 0 everything moved or is ghost, 1 an item stays that is not
/// ghost, 2 usage error or a file that could not be read.
#[derive(Parser)]
#[command(name = "verus-migrate")]
struct Cli {
    #[command(flatten)]
    args: xtask_verus::migrate::MigrateArgs,
}

fn main() -> ExitCode {
    match xtask_verus::migrate::run(&Cli::parse().args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("verus-migrate: {error:#}");
            ExitCode::from(2)
        }
    }
}
