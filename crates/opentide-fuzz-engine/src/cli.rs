//! The engine's command line.

use crate::engine::{self, Options, Report};
use crate::{hooks, targets};
use clap::Parser;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

/// Fuzz one target until the time is up or it crashes.
///
/// Exit status: 0 the time ran out, 2 a usage error or the engine failed. A crash or a
/// timeout of the target ends the process after LibAFL's in-process handler has saved the
/// input to `<out>/crashes`: a timeout ends it with 55, a panic with SIGABRT (134 in a shell),
/// as the `fuzz` profile aborts on panic.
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
    // The targets run tolerantly, as every driver of them does: a fault class
    // `known.toml` lists does not stop a run that is looking for others
    // (`opentide_fuzz::known::Scope`; the loop runs on this thread).
    let _scope = opentide_fuzz::find(name)
        .map(|target| opentide_fuzz::known::Scope::enter(target.name, false));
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

#[cfg(test)]
mod tests {
    use super::*;

    fn args(list: &[&str]) -> Args {
        Args::try_parse_from(std::iter::once("opentide-fuzz-engine").chain(list.iter().copied()))
            .expect("the arguments parse")
    }

    #[test]
    fn the_arguments_parse() {
        let parsed = args(&[
            "magic",
            "--seconds",
            "3",
            "--seed",
            "9",
            "--out",
            "o",
            "a",
            "b",
        ]);
        assert_eq!(parsed.target.as_deref(), Some("magic"));
        assert_eq!((parsed.seconds, parsed.seed), (3, Some(9)));
        assert_eq!(parsed.out, Some(PathBuf::from("o")));
        assert_eq!(parsed.seeds, [PathBuf::from("a"), PathBuf::from("b")]);
        assert!(args(&["--list"]).list);
        assert!(
            Args::try_parse_from(["opentide-fuzz-engine"]).is_err(),
            "a target or --list"
        );
    }

    #[test]
    fn list_and_an_unknown_target_end_cleanly_and_with_a_usage_error() {
        assert_eq!(run(&args(&["--list"])), ExitCode::SUCCESS);
        assert_eq!(run(&args(&["no-such-target"])), ExitCode::from(2));
    }

    #[test]
    fn a_short_run_ends_with_success_and_a_failing_one_with_a_status_of_2() {
        let _one = crate::engine::ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let dir = out.path().join("run");
        let dir = dir.to_str().expect("a UTF-8 path");
        assert_eq!(
            run(&args(&[
                "magic",
                "--seconds",
                "1",
                "--seed",
                "1",
                "--out",
                dir
            ])),
            ExitCode::SUCCESS
        );
        // The output directory is a file: the corpus cannot be made.
        let file = out.path().join("file");
        std::fs::write(&file, b"x").expect("write a file");
        let file = file.to_str().expect("a UTF-8 path");
        assert_eq!(
            run(&args(&["magic", "--seconds", "1", "--out", file])),
            ExitCode::from(2)
        );
    }

    #[test]
    fn seeds_start_the_corpus() {
        let _one = crate::engine::ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let seed = out.path().join("seed");
        std::fs::write(&seed, b"seed input bytes").expect("write the seed");
        let options = Options {
            run: targets::find("magic").expect("the built-in target"),
            duration: Duration::from_millis(200),
            seed: Some(1),
            out: out.path().join("run"),
            seeds: vec![seed],
        };
        let report = engine::fuzz(&options).expect("the loop runs");
        assert!(report.corpus >= 1);
        let missing = Options {
            seeds: vec![out.path().join("absent")],
            out: out.path().join("run2"),
            ..options
        };
        assert!(engine::fuzz(&missing).is_err());
    }
}
