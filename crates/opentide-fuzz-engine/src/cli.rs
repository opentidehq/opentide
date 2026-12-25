//! The engine's command line: `opentide-fuzz-engine <command>`.
//!
//! `cargo xtask fuzz` is how people run it; the commands are:
//!
//! | Command | What |
//! |---------|------|
//! | `run <target>` | The supervisor: workers on `--cores` cores, started again after a crash |
//! | `worker <target>` | One fuzzing process (what `run` starts) |
//! | `cmin <target>` | A corpus cut to the smallest input for each edge |
//! | `triage <dir>` | Crashes grouped by signature, one minimised input each |
//! | `probe`, `trace` | One input, and an input's edges: what `triage` and `cmin` start |
//! | `list` | The targets |

use crate::engine::{self, Options, Report};
use crate::{cmin, guard, hooks, supervisor, targets, triage};
use clap::{Args, Parser, Subcommand};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

/// The engine.
#[derive(Parser, Debug)]
#[command(name = "opentide-fuzz-engine", version)]
pub struct Cli {
    /// What to do
    #[command(subcommand)]
    pub command: Command,
}

/// What the engine can do.
#[derive(Subcommand, Debug)]
pub enum Command {
    /// Print each target's name
    List,
    /// Fuzz a target on several cores until the time is up, starting a worker again after a crash
    ///
    /// Exit status: 0 the time ran out or the plateau came with nothing found, 1 a crash was
    /// kept (the inputs and their `.json` signatures are in `<out>/crashes`), 2 the run could not
    /// happen or the restarts were used up.
    Run(RunArgs),
    /// One fuzzing process: ends when the time is up, or on the first crash (status 55 or 134,
    /// the input saved to `<out>/crashes`)
    Worker(WorkerArgs),
    /// Keep the smallest input for each edge of a corpus
    Cmin(CminArgs),
    /// Group crash inputs by signature and minimise one of each
    Triage(TriageArgs),
    /// Run one input and say how it fails (internal: `triage`'s step)
    #[command(hide = true)]
    Probe(ProbeArgs),
    /// Run each input of a list and print the edges it covers (internal: `cmin`'s step)
    #[command(hide = true)]
    Trace(TraceArgs),
}

/// `run`'s arguments.
#[derive(Args, Debug)]
pub struct RunArgs {
    /// The target (see `list`)
    pub target: String,
    /// How long to fuzz, in seconds
    #[arg(long, default_value_t = 60)]
    pub seconds: u64,
    /// Engine processes, each with its own folder and its own seed
    #[arg(long, default_value_t = 1)]
    pub cores: usize,
    /// The random seed, for a reproducible run (the clock's by default)
    #[arg(long)]
    pub seed: Option<u64>,
    /// Where `corpus/`, `crashes/` and the cores' scratch folders go (`out-<target>` by default)
    #[arg(long)]
    pub out: Option<PathBuf>,
    /// Stop after this many seconds with no new corpus entry on any core
    #[arg(long, value_name = "SECONDS")]
    pub plateau_seconds: Option<u64>,
    /// The most times a worker is started again after a crash, all cores together
    #[arg(long, default_value_t = supervisor::MAX_RESTARTS)]
    pub max_restarts: u32,
    /// The resident-set cap of a worker, in megabytes (0: none)
    #[arg(long, default_value_t = guard::DEFAULT_RSS_LIMIT_MB)]
    pub rss_limit_mb: u64,
    /// The CPU time one run may use, in milliseconds; past ten times it on the wall clock a run
    /// is blocked. Both are timeouts (for the engine's tests: `triage` probes with the default)
    #[arg(long, default_value_t = guard::EXEC_TIMEOUT_MS, hide = true)]
    pub timeout_ms: u64,
    /// Observe every counter in every round: no pruning of the ones no input touches
    #[arg(long)]
    pub no_prune: bool,
    /// The size of the pieces counters are pruned in
    #[arg(long, default_value_t = engine::DEFAULT_CHUNK)]
    pub prune_chunk: usize,
    /// Inputs a pruned round runs before every counter is observed again
    #[arg(long, default_value_t = engine::DEFAULT_RECHECK_EXECS)]
    pub recheck_execs: u64,
    /// Entries one comparison site may put in the comparison log between clears (0: no bound)
    #[arg(long, default_value_t = hooks::DEFAULT_PER_SITE)]
    pub cmp_per_site: u8,
    /// Files and folders that start the corpus (`<out>/corpus` from an earlier run does too)
    pub seeds: Vec<PathBuf>,
}

/// `worker`'s arguments.
#[derive(Args, Debug)]
pub struct WorkerArgs {
    /// The target
    pub target: String,
    /// How long to fuzz, in seconds
    #[arg(long, default_value_t = 60)]
    pub seconds: u64,
    /// The random seed
    #[arg(long)]
    pub seed: Option<u64>,
    /// Where the corpus and the crashes go (`out-<target>` by default)
    #[arg(long)]
    pub out: Option<PathBuf>,
    /// Another core's corpus folder, whose new entries this worker takes in (repeatable)
    #[arg(long, value_name = "DIR")]
    pub sync: Vec<PathBuf>,
    /// The resident-set cap in megabytes (0: none)
    #[arg(long, default_value_t = guard::DEFAULT_RSS_LIMIT_MB)]
    pub rss_limit_mb: u64,
    /// The CPU time one run may use, in milliseconds; past ten times it on the wall clock a run
    /// is blocked. Both are timeouts (for the engine's tests: `triage` probes with the default)
    #[arg(long, default_value_t = guard::EXEC_TIMEOUT_MS, hide = true)]
    pub timeout_ms: u64,
    /// Say nothing but the failures
    #[arg(long)]
    pub quiet: bool,
    /// Observe every counter in every round: no pruning of the ones no input touches
    #[arg(long)]
    pub no_prune: bool,
    /// The size of the pieces counters are pruned in
    #[arg(long, default_value_t = engine::DEFAULT_CHUNK)]
    pub prune_chunk: usize,
    /// Inputs a pruned round runs before every counter is observed again
    #[arg(long, default_value_t = engine::DEFAULT_RECHECK_EXECS)]
    pub recheck_execs: u64,
    /// Entries one comparison site may put in the comparison log between clears (0: no bound)
    #[arg(long, default_value_t = hooks::DEFAULT_PER_SITE)]
    pub cmp_per_site: u8,
    /// Do not log comparisons: CmpLog's input-to-state replacement has nothing to work from
    /// (`cargo xtask fuzz smoke --no-cmplog` shows that `magic` then stays unsolved)
    #[arg(long, hide = true)]
    pub no_cmplog: bool,
    /// Files and folders that start the corpus (random bytes by default)
    pub seeds: Vec<PathBuf>,
}

/// `cmin`'s arguments.
#[derive(Args, Debug)]
pub struct CminArgs {
    /// The target
    pub target: String,
    /// A folder of inputs (repeatable)
    #[arg(long = "dir", value_name = "DIR", required = true)]
    pub dirs: Vec<PathBuf>,
    /// Where the kept inputs go; the one `--dir` (the default) minimises it in place
    #[arg(long, value_name = "DIR")]
    pub out: Option<PathBuf>,
    /// The resident-set cap of a trace in megabytes (0: none)
    #[arg(long, default_value_t = guard::DEFAULT_RSS_LIMIT_MB)]
    pub rss_limit_mb: u64,
}

/// `triage`'s arguments.
#[derive(Args, Debug)]
pub struct TriageArgs {
    /// Folders of crash inputs, at any depth
    #[arg(required = true)]
    pub dirs: Vec<PathBuf>,
    /// The target of an input that has no signature file
    #[arg(long)]
    pub target: Option<String>,
    /// Where the minimised inputs go
    #[arg(long, default_value = "fuzz-triage")]
    pub out: PathBuf,
    /// The most runs to minimise one crash
    #[arg(long, default_value_t = 2000)]
    pub max_probes: usize,
    /// The most seconds to minimise one crash
    #[arg(long, default_value_t = 60)]
    pub seconds: u64,
    /// The resident-set cap of a run in megabytes (0: none)
    #[arg(long, default_value_t = guard::DEFAULT_RSS_LIMIT_MB)]
    pub rss_limit_mb: u64,
    /// Print the crashes as JSON
    #[arg(long)]
    pub json: bool,
}

/// `probe`'s arguments.
#[derive(Args, Debug)]
pub struct ProbeArgs {
    /// The target
    pub target: String,
    /// The input file
    pub input: PathBuf,
    /// Where to write the signature of a failure
    #[arg(long)]
    pub sidecar: PathBuf,
    /// The resident-set cap in megabytes (0: none)
    #[arg(long, default_value_t = guard::DEFAULT_RSS_LIMIT_MB)]
    pub rss_limit_mb: u64,
}

/// `trace`'s arguments.
#[derive(Args, Debug)]
pub struct TraceArgs {
    /// The target
    pub target: String,
    /// A file with one input path a line
    #[arg(long)]
    pub list: PathBuf,
    /// The line to start from
    #[arg(long, default_value_t = 0)]
    pub from: usize,
    /// Where a failure's signature would go
    #[arg(long)]
    pub sidecar: PathBuf,
    /// The resident-set cap in megabytes (0: none)
    #[arg(long, default_value_t = guard::DEFAULT_RSS_LIMIT_MB)]
    pub rss_limit_mb: u64,
}

/// The engine as `main` runs it.
pub fn main() -> ExitCode {
    run(&Cli::parse())
}

/// Runs `cli`: its exit status.
pub fn run(cli: &Cli) -> ExitCode {
    match &cli.command {
        Command::List => {
            for name in targets::listed() {
                println!("{name}");
            }
            ExitCode::SUCCESS
        }
        Command::Run(args) => supervise(args),
        Command::Worker(args) => work(args),
        Command::Cmin(args) => minimise(args),
        Command::Triage(args) => triage_dirs(args),
        Command::Probe(args) => probe(args),
        Command::Trace(args) => trace(args),
    }
}

fn unknown(name: &str) -> ExitCode {
    eprintln!(
        "opentide-fuzz-engine: unknown target {name}; known: {}",
        targets::listed().join(", ")
    );
    ExitCode::from(2)
}

fn fail(error: &anyhow::Error) -> ExitCode {
    eprintln!("opentide-fuzz-engine: {error:#}");
    ExitCode::from(2)
}

fn out_of(out: Option<&PathBuf>, target: &str) -> PathBuf {
    out.cloned()
        .unwrap_or_else(|| PathBuf::from(format!("out-{target}")))
}

fn exe() -> Result<PathBuf, ExitCode> {
    std::env::current_exe().map_err(|error| fail(&error.into()))
}

/// What `run` hands the supervisor.
fn run_options(args: &RunArgs, exe: PathBuf) -> supervisor::Options {
    supervisor::Options {
        exe,
        target: args.target.clone(),
        duration: Duration::from_secs(args.seconds),
        cores: args.cores,
        seed: args.seed,
        out: out_of(args.out.as_ref(), &args.target),
        seeds: args.seeds.clone(),
        plateau: args.plateau_seconds.map(Duration::from_secs),
        max_restarts: args.max_restarts,
        rss_limit_mb: args.rss_limit_mb,
        timeout: Duration::from_millis(args.timeout_ms),
        prune: !args.no_prune,
        chunk: args.prune_chunk,
        recheck_execs: args.recheck_execs,
        cmp_per_site: args.cmp_per_site,
    }
}

fn supervise(args: &RunArgs) -> ExitCode {
    if targets::find(&args.target).is_none() {
        return unknown(&args.target);
    }
    let exe = match exe() {
        Ok(exe) => exe,
        Err(code) => return code,
    };
    let options = run_options(args, exe);
    match supervisor::run(&options) {
        Ok(report) => {
            eprint!("{}", supervisor::render(&report));
            // A figure the nightly reads. It goes under `stats/`: `triage` reads the files
            // directly in the run's folder as crashes. A failure to write it costs the figure.
            let stats = out_of(args.out.as_ref(), &args.target).join("stats");
            let _ = std::fs::create_dir_all(&stats).and_then(|()| {
                std::fs::write(
                    stats.join("summary.json"),
                    supervisor::summary_json(&report),
                )
            });
            if report.ended == supervisor::Ended::RestartsExhausted {
                eprintln!("fuzz: the restarts were used up before the time was");
                ExitCode::from(2)
            } else if report.signatures.is_empty() {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(error) => fail(&error),
    }
}

/// What `worker` hands the engine.
fn worker_options(args: &WorkerArgs, run: engine::RunFn, out: PathBuf) -> Options {
    let mut options = Options::new(run, Duration::from_secs(args.seconds), out);
    options.seed = args.seed;
    options.seeds.clone_from(&args.seeds);
    options.sync.clone_from(&args.sync);
    options.tokens = targets::dictionary(&args.target);
    options.name.clone_from(&args.target);
    options.rss_limit_mb = args.rss_limit_mb;
    options.timeout = Duration::from_millis(args.timeout_ms);
    options.prune = !args.no_prune;
    options.chunk = args.prune_chunk;
    options.recheck_execs = args.recheck_execs;
    options.cmp_per_site = args.cmp_per_site;
    options.cmplog = !args.no_cmplog;
    options
}

fn work(args: &WorkerArgs) -> ExitCode {
    let Some(found) = targets::find(&args.target) else {
        return unknown(&args.target);
    };
    let out = out_of(args.out.as_ref(), &args.target);
    let options = worker_options(args, found.run, out);
    if !args.quiet {
        eprintln!(
            "edges instrumented: {} in {} regions; dictionary of {} tokens",
            hooks::regions().counters(),
            hooks::regions().snapshot().len(),
            options.tokens.len()
        );
    }
    // The targets run tolerantly, as every driver of them does: a fault class `known.toml` lists
    // does not stop a run that is looking for others (`opentide_fuzz::known::Scope`; the loop runs
    // on this thread).
    let _scope = opentide_fuzz::find(&args.target)
        .map(|target| opentide_fuzz::known::Scope::enter(target.name, false));
    match engine::fuzz(&options) {
        Ok(report) => {
            if !args.quiet {
                print_report(&report);
            }
            ExitCode::SUCCESS
        }
        Err(error) => fail(&error),
    }
}

fn minimise(args: &CminArgs) -> ExitCode {
    if targets::find(&args.target).is_none() {
        return unknown(&args.target);
    }
    let exe = match exe() {
        Ok(exe) => exe,
        Err(code) => return code,
    };
    let out = args
        .out
        .clone()
        .or_else(|| (args.dirs.len() == 1).then(|| args.dirs[0].clone()));
    let Some(out) = out else {
        eprintln!("opentide-fuzz-engine: several --dir need an --out");
        return ExitCode::from(2);
    };
    let options = cmin::Options {
        exe,
        target: args.target.clone(),
        dirs: args.dirs.clone(),
        out,
        rss_limit_mb: args.rss_limit_mb,
    };
    match cmin::cmin(&options) {
        Ok(outcome) => {
            for path in &outcome.skipped {
                eprintln!("cmin: left out, it killed the trace: {}", path.display());
            }
            println!(
                "cmin: inputs {} -> {}, bytes {} -> {}, edges {} -> {} (a second run of the kept inputs: {})",
                outcome.inputs,
                outcome.kept,
                outcome.bytes_before,
                outcome.bytes_after,
                outcome.edges_before,
                outcome.edges_kept,
                outcome.edges_rerun
            );
            if let Err(lost) = verdict(&outcome) {
                eprintln!("cmin: {lost} edge(s) lost: the choice of inputs is wrong");
                return ExitCode::from(2);
            }
            ExitCode::SUCCESS
        }
        Err(error) => fail(&error),
    }
}

/// `Err` with the number of edges the kept inputs lost, when they cover fewer than all the inputs.
fn verdict(outcome: &cmin::Outcome) -> Result<(), usize> {
    if outcome.edges_kept < outcome.edges_before {
        return Err(outcome.edges_before - outcome.edges_kept);
    }
    Ok(())
}

fn triage_dirs(args: &TriageArgs) -> ExitCode {
    let exe = match exe() {
        Ok(exe) => exe,
        Err(code) => return code,
    };
    let options = triage::Options {
        exe,
        dirs: args.dirs.clone(),
        target: args.target.clone(),
        out: args.out.clone(),
        max_probes: args.max_probes,
        time: Duration::from_secs(args.seconds),
        rss_limit_mb: args.rss_limit_mb,
    };
    let names = targets::listed();
    match triage::triage(&options, &names) {
        Ok(crashes) => {
            if args.json {
                match serde_json::to_string_pretty(&crashes) {
                    Ok(text) => println!("{text}"),
                    Err(error) => return fail(&error.into()),
                }
            } else {
                match triage::render(&crashes) {
                    Ok(text) => print!("{text}"),
                    Err(error) => return fail(&error),
                }
            }
            ExitCode::SUCCESS
        }
        Err(error) => fail(&error),
    }
}

fn probe(args: &ProbeArgs) -> ExitCode {
    let Some(found) = targets::find(&args.target) else {
        return unknown(&args.target);
    };
    let installed = guard::install(guard::Config {
        target: args.target.clone(),
        sink: guard::Sink::File(args.sidecar.clone()),
        rss_limit_mb: args.rss_limit_mb,
        timeout: guard::EXEC_TIMEOUT,
    });
    if let Err(error) = installed {
        return fail(&error.into());
    }
    let bytes = match std::fs::read(&args.input) {
        Ok(bytes) => bytes,
        Err(error) => return fail(&error.into()),
    };
    guard::enter(&bytes);
    let _ = (found.run)(&mut arbitrary::Unstructured::new(&bytes));
    guard::leave();
    ExitCode::SUCCESS
}

fn trace(args: &TraceArgs) -> ExitCode {
    let Some(found) = targets::find(&args.target) else {
        return unknown(&args.target);
    };
    let _scope = opentide_fuzz::find(&args.target)
        .map(|target| opentide_fuzz::known::Scope::enter(target.name, false));
    match cmin::trace_child(
        found.run,
        &args.list,
        args.from,
        &args.sidecar,
        args.rss_limit_mb,
    ) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => fail(&error),
    }
}

/// The lines `cargo xtask fuzz` reads back.
fn print_report(report: &Report) {
    for line in report_lines(report, hooks::fill()) {
        eprintln!("{line}");
    }
}

/// The lines of `report`, with what the comparison log held (`hooks::fill`).
#[expect(clippy::cast_precision_loss, reason = "an average for the log")]
fn report_lines(report: &Report, fill: (u64, u64, u64)) -> Vec<String> {
    let mut lines = vec![
        format!(
            "start: edges {} of {} counters",
            report.start_edges, report.instrumented
        ),
        format!(
            "end: {} s, {} execs, {:.0} execs/s, corpus {}, edges {} -> {}, {} counters observed",
            report.elapsed.as_secs(),
            report.executions,
            report.per_second(),
            report.corpus,
            report.start_edges,
            report.end_edges,
            report.observed
        ),
    ];
    let (clears, entries, overflowed) = fill;
    if clears > 0 {
        lines.push(format!(
            "cmplog: {clears} logs, {:.0} entries on average, {overflowed} past the {} the log holds",
            entries as f64 / clears as f64,
            hooks::LOG_CAPACITY
        ));
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    fn outcome(edges_before: usize, edges_kept: usize) -> cmin::Outcome {
        cmin::Outcome {
            inputs: 4,
            kept: 2,
            bytes_before: 40,
            bytes_after: 20,
            edges_before,
            edges_kept,
            edges_rerun: edges_kept,
            skipped: Vec::new(),
        }
    }

    #[test]
    fn a_choice_that_loses_edges_is_reported_with_how_many() {
        assert_eq!(verdict(&outcome(9, 6)), Err(3));
        assert_eq!(verdict(&outcome(5, 4)), Err(1));
    }

    #[test]
    fn a_choice_that_keeps_every_edge_passes() {
        assert_eq!(verdict(&outcome(7, 7)), Ok(()));
        assert_eq!(verdict(&outcome(0, 0)), Ok(()));
        // Never produced by `cmin`, but more edges kept than read is no loss.
        assert_eq!(verdict(&outcome(3, 5)), Ok(()));
    }

    fn parse(list: &[&str]) -> Result<Cli, clap::Error> {
        Cli::try_parse_from(std::iter::once("opentide-fuzz-engine").chain(list.iter().copied()))
    }

    #[test]
    fn the_commands_parse() {
        let Command::Run(run) = parse(&[
            "run",
            "kql",
            "--seconds",
            "3",
            "--cores",
            "2",
            "--seed",
            "9",
            "--out",
            "o",
            "--plateau-seconds",
            "30",
            "a",
            "b",
        ])
        .expect("run")
        .command
        else {
            panic!("not run")
        };
        assert_eq!(
            (run.target.as_str(), run.cores, run.seed),
            ("kql", 2, Some(9))
        );
        assert_eq!(run.plateau_seconds, Some(30));
        assert_eq!(run.max_restarts, supervisor::MAX_RESTARTS);
        assert_eq!(run.seeds, [PathBuf::from("a"), PathBuf::from("b")]);
        let Command::Worker(worker) = parse(&[
            "worker", "magic", "--sync", "x", "--sync", "y", "--quiet", "--", "s",
        ])
        .expect("worker")
        .command
        else {
            panic!("not worker")
        };
        assert_eq!(worker.sync.len(), 2);
        assert!(worker.quiet);
        assert_eq!(worker.seeds, [PathBuf::from("s")]);
        assert!(matches!(
            parse(&["list"]).expect("list").command,
            Command::List
        ));
        assert!(parse(&["cmin", "kql"]).is_err(), "a --dir is required");
        assert!(parse(&["cmin", "kql", "--dir", "d"]).is_ok());
        assert!(parse(&["triage"]).is_err(), "a folder is required");
        assert!(parse(&[]).is_err(), "a command is required");
    }

    #[test]
    fn list_and_an_unknown_target_end_cleanly_and_with_a_usage_error() {
        assert_eq!(run(&parse(&["list"]).expect("list")), ExitCode::SUCCESS);
        assert_eq!(
            run(&parse(&["worker", "no-such-target"]).expect("worker")),
            ExitCode::from(2)
        );
        assert_eq!(
            run(&parse(&["run", "no-such-target"]).expect("run")),
            ExitCode::from(2)
        );
    }

    #[test]
    fn a_short_worker_run_ends_with_success_and_a_failing_one_with_a_status_of_2() {
        let _one = crate::engine::ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let dir = out.path().join("run");
        let dir = dir.to_str().expect("a UTF-8 path");
        assert_eq!(
            run(&parse(&[
                "worker",
                "magic",
                "--seconds",
                "1",
                "--seed",
                "1",
                "--out",
                dir,
                "--quiet"
            ])
            .expect("worker")),
            ExitCode::SUCCESS
        );
        // The output directory is a file: the corpus cannot be made.
        let file = out.path().join("file");
        std::fs::write(&file, b"x").expect("write a file");
        let file = file.to_str().expect("a UTF-8 path");
        assert_eq!(
            run(&parse(&[
                "worker",
                "magic",
                "--seconds",
                "1",
                "--out",
                file,
                "--quiet"
            ])
            .expect("worker")),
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
        let mut options = Options::new(
            targets::find("magic").expect("the built-in target").run,
            Duration::from_millis(200),
            out.path().join("run"),
        );
        options.seed = Some(1);
        options.seeds = vec![seed];
        let report = engine::fuzz(&options).expect("the loop runs");
        assert!(report.corpus >= 1);
        // A seed that is not there is skipped, not an error: `run` hands a worker the folders
        // it has, and a corpus folder an earlier run never made is one of them.
        options.seeds = vec![out.path().join("absent")];
        options.out = out.path().join("run2");
        assert!(engine::fuzz(&options).is_ok());
    }

    fn report() -> Report {
        Report {
            instrumented: 40,
            executions: 500,
            corpus: 7,
            start_edges: 3,
            end_edges: 9,
            elapsed: Duration::from_secs(10),
            loop_executions: 400,
            loop_elapsed: Duration::from_secs(8),
            observed: 16,
        }
    }

    #[test]
    fn the_report_has_the_lines_the_xtask_reads_back() {
        let lines = report_lines(&report(), (4, 11, 1));
        assert_eq!(
            lines,
            [
                "start: edges 3 of 40 counters",
                "end: 10 s, 500 execs, 50 execs/s, corpus 7, edges 3 -> 9, 16 counters observed",
                "cmplog: 4 logs, 3 entries on average, 1 past the 16384 the log holds",
            ]
        );
    }

    #[test]
    fn a_report_of_no_cleared_logs_has_no_comparison_line() {
        assert_eq!(report_lines(&report(), (0, 0, 0)).len(), 2);
        assert_eq!(report_lines(&report(), (1, 0, 0)).len(), 3);
    }

    fn nothing(_: &mut arbitrary::Unstructured<'_>) -> arbitrary::Result<()> {
        Ok(())
    }

    #[test]
    fn a_worker_is_set_up_from_its_arguments() {
        let Command::Worker(args) = parse(&[
            "worker",
            "magic",
            "--seconds",
            "7",
            "--seed",
            "5",
            "--rss-limit-mb",
            "300",
            "--timeout-ms",
            "250",
            "--prune-chunk",
            "32",
            "--recheck-execs",
            "77",
            "--cmp-per-site",
            "3",
            "--sync",
            "peer",
            "--",
            "seed",
        ])
        .expect("worker")
        .command
        else {
            panic!("not a worker");
        };
        let options = worker_options(&args, nothing, PathBuf::from("o"));
        assert_eq!(options.duration, Duration::from_secs(7));
        assert_eq!(options.seed, Some(5));
        assert_eq!(options.out, PathBuf::from("o"));
        assert_eq!(options.seeds, [PathBuf::from("seed")]);
        assert_eq!(options.sync, [PathBuf::from("peer")]);
        assert_eq!(options.name, "magic");
        assert_eq!(options.rss_limit_mb, 300);
        assert_eq!(options.timeout, Duration::from_millis(250));
        assert!(options.prune);
        assert_eq!(options.chunk, 32);
        assert_eq!(options.recheck_execs, 77);
        assert_eq!(options.cmp_per_site, 3);
        assert!(options.cmplog);
        let Command::Worker(args) = parse(&["worker", "magic", "--no-prune"])
            .expect("worker")
            .command
        else {
            panic!("not a worker");
        };
        let defaults = worker_options(&args, nothing, PathBuf::from("o"));
        assert!(!defaults.prune);
        assert_eq!(defaults.timeout, guard::EXEC_TIMEOUT);
        let Command::Worker(args) = parse(&["worker", "magic", "--no-cmplog"])
            .expect("worker")
            .command
        else {
            panic!("not a worker");
        };
        assert!(!worker_options(&args, nothing, PathBuf::from("o")).cmplog);
    }

    #[test]
    fn a_run_is_set_up_from_its_arguments() {
        let Command::Run(args) = parse(&[
            "run",
            "magic",
            "--seconds",
            "9",
            "--cores",
            "3",
            "--seed",
            "4",
            "--plateau-seconds",
            "30",
            "--max-restarts",
            "6",
            "--rss-limit-mb",
            "200",
            "--timeout-ms",
            "350",
            "--prune-chunk",
            "64",
            "--recheck-execs",
            "88",
            "--cmp-per-site",
            "2",
            "--out",
            "o",
            "a",
        ])
        .expect("run")
        .command
        else {
            panic!("not a run");
        };
        let options = run_options(&args, PathBuf::from("engine"));
        assert_eq!(options.exe, PathBuf::from("engine"));
        assert_eq!(options.target, "magic");
        assert_eq!(options.duration, Duration::from_secs(9));
        assert_eq!(options.cores, 3);
        assert_eq!(options.seed, Some(4));
        assert_eq!(options.out, PathBuf::from("o"));
        assert_eq!(options.seeds, [PathBuf::from("a")]);
        assert_eq!(options.plateau, Some(Duration::from_secs(30)));
        assert_eq!(options.max_restarts, 6);
        assert_eq!(options.rss_limit_mb, 200);
        assert_eq!(options.timeout, Duration::from_millis(350));
        assert!(options.prune);
        assert_eq!(options.chunk, 64);
        assert_eq!(options.recheck_execs, 88);
        assert_eq!(options.cmp_per_site, 2);
        let Command::Run(args) = parse(&["run", "magic", "--no-prune"]).expect("run").command
        else {
            panic!("not a run");
        };
        let options = run_options(&args, PathBuf::from("engine"));
        assert!(!options.prune);
        assert_eq!(options.plateau, None);
        assert_eq!(options.timeout, guard::EXEC_TIMEOUT);
        assert_eq!(options.out, PathBuf::from("out-magic"));
    }
}
