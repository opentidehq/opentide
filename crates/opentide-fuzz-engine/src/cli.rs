//! The engine's command line.

use crate::engine::{self, Options, Report};
use crate::{hooks, targets};
use clap::Parser;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

/// Fuzz one target until the time is up or it crashes.
///
/// Exit status: 0 the time ran out, 2 a usage error or the engine failed; a crash or a
/// timeout of the target ends the process with the status LibAFL's in-process handler
/// gives (55) after saving the input to `<out>/crashes`.
#[derive(Parser, Debug)]
#[command(name = "opentide-fuzz-engine")]
pub struct Args {
    /// The target to fuzz (see --list)
    #[arg(required_unless_present = "list")]
    pub target: Option<String>,
    /// Print each target's name and exit
    #[arg(long)]
    pub list: bool,
    /// How long to fuzz, in seconds
    #[arg(long, default_value_t = 60)]
    pub seconds: u64,
    /// The random seed, for a reproducible run (the clock's by default)
    #[arg(long)]
    pub seed: Option<u64>,
    /// Where the corpus and the crashes go (`out-<target>` by default)
    #[arg(long)]
    pub out: Option<PathBuf>,
    /// Files that start the corpus (random bytes by default)
    pub seeds: Vec<PathBuf>,
}

/// The engine as `main` runs it.
pub fn main() -> ExitCode {
    run(&Args::parse())
}

/// Runs `args`: its exit status.
pub fn run(args: &Args) -> ExitCode {
    if args.list {
        for (name, _) in targets::all() {
            println!("{name}");
        }
        return ExitCode::SUCCESS;
    }
    let Some(name) = args.target.as_deref() else {
        eprintln!("opentide-fuzz-engine: no target given");
        return ExitCode::from(2);
    };
    let Some(run) = targets::find(name) else {
        let names: Vec<_> = targets::all().into_iter().map(|(name, _)| name).collect();
        eprintln!(
            "opentide-fuzz-engine: unknown target {name}; known: {}",
            names.join(", ")
        );
        return ExitCode::from(2);
    };
    let options = Options {
        run,
        duration: Duration::from_secs(args.seconds),
        seed: args.seed,
        out: args
            .out
            .clone()
            .unwrap_or_else(|| PathBuf::from(format!("out-{name}"))),
        seeds: args.seeds.clone(),
    };
    eprintln!(
        "edges instrumented: {} in {} regions",
        hooks::regions().counters(),
        hooks::regions().snapshot().len()
    );
    match engine::fuzz(&options) {
        Ok(report) => {
            print_report(&report);
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("opentide-fuzz-engine: {error:#}");
            ExitCode::from(2)
        }
    }
}

/// The two lines `cargo xtask fuzz` reads back.
fn print_report(report: &Report) {
    eprintln!(
        "start: edges {} of {} counters",
        report.start_edges, report.instrumented
    );
    eprintln!(
        "end: {} s, {} execs, {:.0} execs/s, corpus {}, edges {} -> {}",
        report.elapsed.as_secs(),
        report.executions,
        report.per_second(),
        report.corpus,
        report.start_edges,
        report.end_edges
    );
}
