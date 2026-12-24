//! `cargo xtask throughput`: each language's parse and analysis, counted with
//! callgrind in instructions and in allocator calls, and held to
//! `tests/bench/instructions.toml` (#1571, ADR 0014).
//!
//! The tables of [`TABLES`] are counted the same way, a case at a time: the
//! first use of each embedded dataset, and a deploy plan's modifiers
//! (`crates/opentide-compile/benches/modifiers.rs`, #3401).
//!
//! The bench binary `crates/opentide-analysis/benches/throughput.rs` lists
//! the languages (`--list`) and runs one counted pass of a language, mode
//! (`parse`, `analyze`) and input set (`corpus`, `external`) after its
//! warm-up (`--count`); callgrind counts that pass's instructions alone
//! (`--toggle-collect=throughput::counted`). Instructions are deterministic
//! for a build and an input, where time is not, once the shared libraries are
//! left out: only the bench binary's own code is counted. glibc's malloc and
//! string routines move with the glibc version, the CPU a routine is chosen
//! for and the allocation order (each process seeds its hash maps): with them,
//! one pass differed from the next by 1.5% and from CI's by 3%; without them,
//! by under 0.1%. Each pass is still counted [`RUNS`] times: the check holds
//! the lowest to its budget within [`DRIFT_TOLERANCE`], and a record writes the
//! highest. A count that falls further is a notice: record the budgets again
//! (`--record`) in the same pull request, so that the gain is kept. The budgets
//! file names the environment it was recorded in (valgrind, glibc, the
//! architecture), and a check elsewhere warns.
//!
//! A check leaves every run of every pass in [`COUNTS_FILE`], and on GitHub
//! Actions prints the same document in its log ([`LOG_MARKER`]), so that
//! `--record-from` writes the budgets from a check that ran on the pinned
//! runner, by the rules of `--record`, without an `ubuntu-24.04` host of one's
//! own: the highest run of each pass, and the environment the counts name,
//! which must be the one the budgets file names.
//!
//! Leaving glibc out leaves out what malloc and free do, so each pass has a
//! second budget, `<pass>_allocations`: how many times the counted pass
//! enters the allocator ([`ALLOCATORS`]), read as the executions of each
//! allocator's first instruction (`--dump-instr=yes`), whoever called it.
//! Callgrind's call arcs (`calls=`) are not used: whether it records
//! `__rust_alloc`'s tail jump into `malloc` as a call of its own depends on
//! the code's layout: on #1624 the arcs over the warm-up and counted passes
//! of CQL's and Falco's corpus analyses rose by 7,312 and 10,049 while their
//! allocations fell. An instruction's execution count is the same however it
//! was reached, and it counts only the counted pass, as the instructions do.
//! It does not vary from run to run (ten runs of Exabeam's corpus analysis
//! gave one count), so it is held within `allocation_slack`: a few calls, or
//! a thousandth of a large budget.

use anyhow::{Context, Result, bail};
use clap::builder::TypedValueParser as _;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// How far a count may rise above its budget before the check fails, and fall
/// below it before the check asks for a record, where the budgets were recorded
/// (`ubuntu-24.04`, the environment the file names). There two runs differ by
/// under 0.1%, so a bigger step is a change of the code: a rise is a
/// regression to recover or to record on purpose, and a rise inside a wider
/// band would add up with the next (#2505 re-recorded 41 counts that had crept
/// up by 3.0%). A fall is a gain to record: a notice, never a failure, so one
/// that merged unrecorded does not fail every pull request after it.
/// `scripts/ci/throughput_drift.py` reads the same number as its threshold, as
/// a backstop for what two pull requests do together; a test holds them equal.
pub const DRIFT_TOLERANCE: f64 = 0.01;

/// The wider band of a check on an environment other than the one the budgets
/// were recorded in (a local run): a glibc or valgrind of another version
/// moves every count by several percent, which says nothing of the code.
pub const TOLERANCE: f64 = 0.03;

/// How many allocator calls a count may differ from a small budget by. The count
/// does not vary from run to run, but the earlier count of call arcs did by
/// one from machine to machine: on CI's runner Exabeam's corpus analysis made
/// one call more than here,
/// on the same build inputs, valgrind and glibc (a CPU-dependent choice in a
/// dependency; #1581). Below the smallest input set's number of analyses, so
/// one allocation more a call still fails.
pub const ALLOCATION_SLACK: u64 = 2;

/// How many allocator calls a count may differ from `budget` by:
/// [`ALLOCATION_SLACK`], or a thousandth of a budget that is larger. 33 calls
/// more in 585,292 are no regression worth a red check.
fn allocation_slack(budget: u64) -> u64 {
    ALLOCATION_SLACK.max(budget / 1_000)
}

/// Where the callgrind profiles of the last run are kept.
pub const PROFILES: &str = "target/throughput";

/// The file in [`PROFILES`] that `--check` leaves behind: every count beside
/// the budget it was held to, and each of its runs (`counts_json`). CI keeps it
/// from each push to the base branch, and `scripts/ci/throughput_drift.py`
/// reads the last few (ADR 0014, "Drift"); `--record-from` records from it.
pub const COUNTS_FILE: &str = "counts.json";

/// How the counts file is laid out; the drift script refuses another. The
/// runs, the languages asked for and the rows without a budget were added to
/// it without a change of schema: the drift script reads none of them, and
/// skips a row whose budget is null.
pub const COUNTS_SCHEMA: u64 = 1;

/// What starts each line of the counts document a check prints in a GitHub
/// Actions log: `--record-from` reads the lines after it, whatever the log
/// puts before it (a timestamp, the job's and the step's names). A passing
/// check uploads no artifact, so its log is where its counts are.
pub const LOG_MARKER: &str = "throughput-counts| ";

/// How many times each pass is counted (the default of `--runs`).
pub const RUNS: usize = 3;

const MODES: [&str; 2] = ["parse", "analyze"];
const SETS: [&str; 2] = ["corpus", "external"];

/// `cargo xtask throughput` arguments.
#[derive(Debug, clap::Args)]
pub struct ThroughputArgs {
    /// Hold the counts to the budgets: exit 1 when an instruction count is
    /// more than 1% over its budget (3% where the budgets were not recorded),
    /// or an allocator-call count more than its slack over. One under is a
    /// notice.
    #[arg(long, conflicts_with = "record")]
    pub check: bool,
    /// Write the counts as the new budgets.
    #[arg(long)]
    pub record: bool,
    /// Write the budgets from a check's counts instead of counting: its
    /// `counts.json`, the folder of its `throughput-profiles` artifact, or its
    /// job's log. The highest run of each pass, as `--record` writes; refused
    /// unless the counts were taken in the environment the budgets file names.
    #[arg(long, value_name = "COUNTS", conflicts_with_all = ["check", "record"])]
    pub record_from: Option<PathBuf>,
    /// The budgets file.
    #[arg(long, default_value = "tests/bench/instructions.toml")]
    pub budgets: PathBuf,
    /// Only these languages (names as the bench binary lists them).
    #[arg(long = "language")]
    pub languages: Vec<String>,
    /// How many times each pass is counted: the check takes the lowest, a
    /// record the highest (with `--record-from`, how many runs each pass of
    /// the counts must have).
    #[arg(long, default_value_t = RUNS, value_parser = clap::value_parser!(u8).range(1..).map(usize::from))]
    pub runs: usize,
}

/// One counted pass.
#[derive(Debug, Clone)]
struct Count {
    language: String,
    key: String,
    /// The run kept: the lowest for a check, the highest for a record.
    instructions: u64,
    /// Every run's count, in the order they ran.
    runs: Vec<u64>,
    bytes: u64,
}

/// Runs `cargo xtask throughput`.
pub fn main(args: &ThroughputArgs) -> ExitCode {
    match run(args, Path::new(PROFILES), &output) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("throughput: {error:#}");
            ExitCode::from(2)
        }
    }
}

/// Counts, then records or checks: true when the counts are recorded or
/// within their budgets. A check with no budgets file stops before counting,
/// which takes minutes.
fn run(args: &ThroughputArgs, profiles: &Path, run_command: Run) -> Result<bool> {
    if let Some(from) = &args.record_from {
        record_from(args, from)?;
        return Ok(true);
    }
    if !args.record && !args.budgets.exists() {
        bail!(
            "no budgets at {}: record them with `cargo xtask throughput --record`",
            args.budgets.display()
        );
    }
    let counts = counts(args, profiles, run_command)?;
    let environment = environment();
    if args.record {
        record(args, &counts, &environment)?;
        return Ok(true);
    }
    check(args, &counts, &environment)
}

/// Runs a command and returns what it printed: [`output`], or a fake in the
/// tests, so that what is built and counted is tested without cargo or
/// valgrind.
type Run<'a> = &'a (dyn Fn(&mut Command) -> Result<String> + Sync);

/// Whether `name` is one of the [`TABLES`] rather than a language.
fn is_table(name: &str) -> bool {
    TABLES.iter().any(|t| t.name == name)
}

/// Every pass of the languages asked for, counted `args.runs` times: the
/// lowest for a check, the highest for a record. The callgrind profiles go
/// to `profiles`, cleared first.
fn counts(args: &ThroughputArgs, profiles: &Path, run: Run) -> Result<Vec<Count>> {
    let binary = build(run, "opentide-analysis", &["queries"], "throughput")?;
    let listed = run(Command::new(&binary).arg("--list"))?;
    let listed: Vec<&str> = listed.lines().collect();
    // A table is not a language: its bench's cases, each counted whole
    // ([`TABLES`], below).
    let wanted: Vec<&String> = args.languages.iter().filter(|l| !is_table(l)).collect();
    let tables: Vec<&Table> = TABLES
        .iter()
        .filter(|t| args.languages.is_empty() || args.languages.iter().any(|l| l == t.name))
        .collect();
    if let Some(unknown) = wanted.iter().find(|l| !listed.contains(&l.as_str())) {
        bail!(
            "unknown language {unknown:?}: the bench lists {}, and the tables {}",
            listed.join(", "),
            TABLES.map(|t| format!("`{}`", t.name)).join(", ")
        );
    }
    let languages: Vec<&str> = listed
        .into_iter()
        .filter(|l| {
            if args.languages.is_empty() {
                true
            } else {
                wanted.iter().any(|w| w == l)
            }
        })
        .collect();
    let cases: Vec<(&str, &str, &str, usize)> = languages
        .iter()
        .flat_map(|l| {
            MODES.iter().flat_map(move |m| {
                SETS.iter()
                    .flat_map(move |s| (0..args.runs).map(move |r| (*l, *m, *s, r)))
            })
        })
        .collect();
    // The profiles are kept, to trace a count that moved (CI uploads them
    // when the check fails); each run starts the directory afresh.
    if profiles.exists() {
        std::fs::remove_dir_all(profiles)
            .with_context(|| format!("clearing {}", profiles.display()))?;
    }
    std::fs::create_dir_all(profiles)
        .with_context(|| format!("creating {}", profiles.display()))?;
    let runs = crate::parallel::in_order(&cases, |&(language, mode, set, pass)| {
        count(run, &binary, profiles, language, mode, set, pass)
    })
    .into_iter()
    .collect::<Result<Vec<_>>>()?;
    let mut table_runs = Vec::new();
    for table in tables {
        table_runs.extend(table_counts(args, table, profiles, run)?);
    }
    // Each pass's runs (its instructions, then its allocations, a run after
    // the other): the lowest for a check, the highest for a record.
    let mut counts: Vec<Count> = Vec::new();
    for run in runs.into_iter().flatten().chain(table_runs) {
        match counts
            .iter_mut()
            .find(|c| c.language == run.language && c.key == run.key)
        {
            Some(kept) if args.record => {
                kept.instructions = kept.instructions.max(run.instructions);
                kept.runs.push(run.instructions);
            }
            Some(kept) => {
                kept.instructions = kept.instructions.min(run.instructions);
                kept.runs.push(run.instructions);
            }
            None => counts.push(run),
        }
    }
    if counts.is_empty() {
        bail!("no language to count");
    }
    Ok(counts)
}

/// Writes the budgets.
fn record(args: &ThroughputArgs, counts: &[Count], environment: &str) -> Result<()> {
    // A whole record writes the file anew (a language gone from the bench
    // goes from it); `--language` merges into the budgets there are.
    let mut budgets = if args.languages.is_empty() || !args.budgets.exists() {
        BTreeMap::new()
    } else {
        read_budgets(&args.budgets)?
    };
    for c in counts {
        budgets
            .entry(c.language.clone())
            .or_default()
            .insert(c.key.clone(), c.instructions);
    }
    std::fs::write(&args.budgets, budgets_toml(&budgets, environment))
        .with_context(|| format!("writing {}", args.budgets.display()))?;
    println!(
        "throughput: {} counts recorded in {} ({environment})",
        counts.len(),
        args.budgets.display()
    );
    Ok(())
}

/// Holds the counts to the budgets: false when one is over, has none, or a
/// budget is stale (and `--check` is given). One under is a notice.
fn check(args: &ThroughputArgs, counts: &[Count], environment: &str) -> Result<bool> {
    let text = std::fs::read_to_string(&args.budgets)
        .with_context(|| format!("reading {}", args.budgets.display()))?;
    let budgets = parse_budgets(&text, &args.budgets)?;
    let recorded = recorded_environment(&text);
    if recorded.as_deref() != Some(environment) {
        println!(
            "::warning::throughput: the budgets were recorded on {}, this is {environment}: \
             the bench's own code should count the same, but compare with care",
            recorded.as_deref().unwrap_or("an unnamed environment")
        );
    }
    let tolerance = tolerance_for(recorded.as_deref(), environment);
    let mut ok = true;
    let mut report = String::from(
        "| language | pass | instructions | per byte | budget | change |\n|---|---|---:|---:|---:|---:|\n",
    );
    for c in counts {
        let budget = budgets
            .get(&c.language)
            .and_then(|b| b.get(&c.key))
            .copied();
        let (shown, verdict) = match budget {
            None => ("—".to_owned(), Verdict::Missing),
            Some(b) => (b.to_string(), judge(&c.key, c.instructions, b, tolerance)),
        };
        let per_byte = per_byte(c);
        let change = budget.map_or_else(String::new, |b| change(&c.key, c.instructions, b));
        report.push_str(&format!(
            "| {} | {} | {} | {per_byte} | {shown} | {change} {} |\n",
            c.language,
            c.key,
            c.instructions,
            verdict.mark()
        ));
        if verdict.fails() {
            ok &= !args.check;
        }
        if let Some(notice) = gain(c, verdict, &change) {
            println!("{notice}");
        }
    }
    // A budget no pass counted: a language or a pass gone from the bench.
    if args.languages.is_empty() {
        for (language, keys) in &budgets {
            for key in keys.keys() {
                if !counts
                    .iter()
                    .any(|c| &c.language == language && &c.key == key)
                {
                    report.push_str(&format!("| {language} | {key} | — | | | **stale** |\n"));
                    ok &= !args.check;
                }
            }
        }
    }
    print!("{report}");
    let document = counts_json(
        counts,
        &budgets,
        environment,
        &std::env::var("GITHUB_SHA").unwrap_or_default(),
        &args.languages,
    );
    write_counts(Path::new(PROFILES), &document);
    if logs_counts(std::env::var_os("GITHUB_ACTIONS").as_deref()) {
        // A passing check uploads no artifact: its log carries the counts.
        print!("{}", counts_log(&document));
    }
    if let Some(summary) = std::env::var_os("GITHUB_STEP_SUMMARY") {
        // The step summary is a convenience: the table is on stdout too.
        let _ = std::fs::OpenOptions::new()
            .append(true)
            .open(summary)
            .and_then(|mut f| std::io::Write::write_all(&mut f, report.as_bytes()));
    }
    if !ok {
        eprintln!(
            "throughput: an instruction count is more than {:.0}% over its budget, an \
             allocator-call count is over by more than {ALLOCATION_SLACK} and 0.1%, a count has \
             no budget, or a budget is stale. A rise is a regression: recover it. A rise made on \
             purpose is a cost: in this pull request, record the budgets again on the image they are recorded on, `ubuntu-24.04`: with `cargo xtask \
             throughput --record` there, or with `--record-from` this run's counts (the \
             `throughput-profiles` artifact, or this job's log), docs/engine/THROUGHPUT.md, \
             \"Record the budgets\"; and give the reason in the pull request (ADR 0014)",
            tolerance * 100.0
        );
    }
    Ok(ok)
}

/// Every count beside its budget, as the drift check reads it, with each of
/// its runs, as `--record-from` reads it. Each file carries the budget its run
/// was held to, so a record between two runs starts the drift over instead of
/// reading as a fall; a count with no budget has a null one, which the drift
/// check skips and a record writes. `languages` are the ones the check was
/// asked for (none: all of them).
fn counts_json(
    counts: &[Count],
    budgets: &Budgets,
    environment: &str,
    sha: &str,
    languages: &[String],
) -> String {
    let rows: Vec<serde_json::Value> = counts
        .iter()
        .map(|c| {
            let budget = budgets.get(&c.language).and_then(|b| b.get(&c.key));
            serde_json::json!({
                "language": c.language,
                "key": c.key,
                "count": c.instructions,
                "runs": c.runs,
                "budget": budget,
            })
        })
        .collect();
    let document = serde_json::json!({
        "schema": COUNTS_SCHEMA,
        "environment": environment,
        "sha": sha,
        "languages": languages,
        "rows": rows,
    });
    // A `serde_json::Value` always serialises.
    serde_json::to_string_pretty(&document).unwrap_or_default() + "\n"
}

/// Leaves the counts in `dir` (the check's [`PROFILES`]). A convenience, like
/// the step summary: a check does not fail because the file could not be
/// written.
fn write_counts(dir: &Path, document: &str) {
    let path = dir.join(COUNTS_FILE);
    if let Err(error) = std::fs::write(&path, document) {
        eprintln!("throughput: not writing {}: {error}", path.display());
    }
}

/// Whether a check prints its counts in its log: on GitHub Actions
/// (`GITHUB_ACTIONS=true`), where it has no other way out of a passing job.
fn logs_counts(github_actions: Option<&std::ffi::OsStr>) -> bool {
    github_actions.is_some_and(|v| v == "true")
}

/// The counts document as a check prints it in a GitHub Actions log: folded
/// in a group, each line after [`LOG_MARKER`].
fn counts_log(document: &str) -> String {
    let mut out = String::from(
        "::group::The counts, for `cargo xtask throughput --record-from` (this log)\n",
    );
    for line in document.lines() {
        out.push_str(LOG_MARKER);
        out.push_str(line);
        out.push('\n');
    }
    out.push_str("::endgroup::\n");
    out
}

/// A counts file, as `--record-from` reads it.
#[derive(Debug, serde::Deserialize)]
struct CountsDocument {
    schema: u64,
    environment: String,
    #[serde(default)]
    sha: String,
    languages: Vec<String>,
    rows: Vec<CountsRow>,
}

/// A row of a counts file.
#[derive(Debug, serde::Deserialize)]
struct CountsRow {
    language: String,
    key: String,
    count: u64,
    runs: Vec<u64>,
}

/// The counts document at `path`: a counts file, a folder that holds one (a
/// downloaded `throughput-profiles` artifact), or a log a check printed it in
/// (the lines after [`LOG_MARKER`]).
fn read_counts(path: &Path) -> Result<CountsDocument> {
    let file = if path.is_dir() {
        path.join(COUNTS_FILE)
    } else {
        path.to_owned()
    };
    let text =
        std::fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
    let logged: Vec<&str> = text
        .lines()
        .filter_map(|line| line.split_once(LOG_MARKER).map(|(_, rest)| rest))
        .collect();
    let json = if logged.is_empty() {
        text
    } else {
        logged.join("\n")
    };
    let document: CountsDocument = serde_json::from_str(&json).with_context(|| {
        format!(
            "parsing the counts in {} (a check before `--record-from` wrote no runs: \
             count again)",
            file.display()
        )
    })?;
    if document.schema != COUNTS_SCHEMA {
        bail!(
            "{}: counts of schema {}, this xtask reads {COUNTS_SCHEMA}",
            file.display(),
            document.schema
        );
    }
    Ok(document)
}

/// The budget a row records: its highest run, as `--record` keeps. Refused
/// when it has not `runs` runs, or when its count is not its lowest run, which
/// is what a check writes (a file edited by hand).
fn highest_run(row: &CountsRow, runs: usize) -> Result<u64> {
    if row.runs.len() != runs {
        bail!(
            "{} {}: {} runs, a record takes the highest of {runs} (`--runs`)",
            row.language,
            row.key,
            row.runs.len()
        );
    }
    // Not empty: `--runs` is at least 1.
    let lowest = row.runs.iter().min().copied().unwrap_or_default();
    if row.count != lowest {
        bail!(
            "{} {}: the count {} is not the lowest of its runs {:?}, as a check writes it",
            row.language,
            row.key,
            row.count,
            row.runs
        );
    }
    Ok(row.runs.iter().max().copied().unwrap_or_default())
}

/// Writes the budgets from a check's counts (`--record-from`), by the rules of
/// `--record`: the highest run of each pass, the whole file anew unless
/// `--language` names what to merge, and the environment line the counts'
/// own, which must be the one the budgets file names already (the pinned
/// image). Nothing is counted.
fn record_from(args: &ThroughputArgs, from: &Path) -> Result<()> {
    let document = read_counts(from)?;
    let text = std::fs::read_to_string(&args.budgets).with_context(|| {
        format!(
            "reading {}, whose environment line the counts must match",
            args.budgets.display()
        )
    })?;
    let Some(pinned) = recorded_environment(&text) else {
        bail!(
            "{} names no environment to hold the counts to: record on the pinned image with \
             `--record`",
            args.budgets.display()
        );
    };
    if document.environment != pinned {
        bail!(
            "the counts were taken on {}, the budgets are recorded on {pinned}: count on the \
             pinned image (ci.yml's `throughput` job)",
            document.environment
        );
    }
    if args.languages.is_empty() && !document.languages.is_empty() {
        bail!(
            "the counts are of {} alone: record them with `--language`",
            document.languages.join(", ")
        );
    }
    if let Some(missing) = args
        .languages
        .iter()
        .find(|l| !document.rows.iter().any(|r| &r.language == *l))
    {
        bail!("the counts have no {missing:?}");
    }
    let counts = document
        .rows
        .iter()
        .filter(|r| args.languages.is_empty() || args.languages.contains(&r.language))
        .map(|r| {
            Ok(Count {
                language: r.language.clone(),
                key: r.key.clone(),
                instructions: highest_run(r, args.runs)?,
                runs: r.runs.clone(),
                bytes: 0,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    if counts.is_empty() {
        bail!("{}: no counts", from.display());
    }
    record(args, &counts, &document.environment)?;
    println!(
        "throughput: from the counts of {}",
        if document.sha.is_empty() {
            "an unnamed commit"
        } else {
            &document.sha
        }
    );
    Ok(())
}

/// Where the counts are taken: the valgrind and glibc versions and the
/// architecture, which the counts depend on.
fn environment() -> String {
    let first_line = |program: &str, arg: &str| {
        Command::new(program)
            .arg(arg)
            .output()
            .ok()
            .and_then(|o| String::from_utf8(o.stdout).ok())
            .and_then(|t| t.lines().next().map(str::to_owned))
            .unwrap_or_else(|| format!("{program}?"))
    };
    format!(
        "{}, {}, {}",
        first_line("valgrind", "--version"),
        first_line("getconf", "GNU_LIBC_VERSION"),
        std::env::consts::ARCH
    )
}

const ENVIRONMENT: &str = "# Recorded on: ";

/// The environment a budgets file names, if it names one.
fn recorded_environment(text: &str) -> Option<String> {
    text.lines()
        .find_map(|l| l.strip_prefix(ENVIRONMENT))
        .map(str::to_owned)
}

/// A count against its budget.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Verdict {
    Within,
    Over,
    Under,
    Missing,
}

impl Verdict {
    /// Whether `--check` fails on it. A fall does not: a gain left unrecorded
    /// would fail every later pull request, and the drift check reports it.
    fn fails(self) -> bool {
        matches!(self, Self::Over | Self::Missing)
    }

    fn mark(self) -> &'static str {
        match self {
            Self::Within => "",
            Self::Over => "**over**",
            Self::Under => "**under: record again**",
            Self::Missing => "**no budget**",
        }
    }
}

/// The notice of a count under its budget by *change*, for the pull request's
/// page on GitHub: it passes, and its budget is to be recorded.
fn gain(count: &Count, verdict: Verdict, change: &str) -> Option<String> {
    (verdict == Verdict::Under).then(|| {
        format!(
            "::notice::throughput: {} {} is under its budget ({change}): a gain to record \
             (docs/engine/THROUGHPUT.md, \"Record the budgets\")",
            count.language, count.key
        )
    })
}

#[expect(
    clippy::cast_precision_loss,
    reason = "instruction counts, far below 2^52"
)]
fn verdict(count: u64, budget: u64, tolerance: f64) -> Verdict {
    let ratio = count as f64 / budget.max(1) as f64;
    if ratio > 1.0 + tolerance {
        Verdict::Over
    } else if ratio < 1.0 - tolerance {
        Verdict::Under
    } else {
        Verdict::Within
    }
}

/// The band an instruction count is held to: [`DRIFT_TOLERANCE`] where the
/// budgets were recorded, [`TOLERANCE`] anywhere else.
fn tolerance_for(recorded: Option<&str>, environment: &str) -> f64 {
    if recorded == Some(environment) {
        DRIFT_TOLERANCE
    } else {
        TOLERANCE
    }
}

/// A count against its budget: an instruction count within `tolerance`,
/// an allocator-call count within [`allocation_slack`] calls.
fn judge(key: &str, count: u64, budget: u64, tolerance: f64) -> Verdict {
    if key.ends_with("_allocations") {
        let slack = allocation_slack(budget);
        if count > budget + slack {
            Verdict::Over
        } else if count + slack < budget {
            Verdict::Under
        } else {
            Verdict::Within
        }
    } else {
        verdict(count, budget, tolerance)
    }
}

#[expect(
    clippy::cast_precision_loss,
    reason = "instruction counts, far below 2^52"
)]
fn change(key: &str, count: u64, budget: u64) -> String {
    if key.ends_with("_allocations") {
        // Held exactly: the difference itself, which a percentage rounds away.
        let difference = i128::from(count) - i128::from(budget);
        return format!("{difference:+}");
    }
    format!(
        "{:+.1}%",
        (count as f64 / budget.max(1) as f64 - 1.0) * 100.0
    )
}

/// A pass's instructions per byte of its input, for the report: none for an
/// allocator count or a table's case, which reads no input of its own.
fn per_byte(c: &Count) -> String {
    if c.key.ends_with("_allocations") || is_table(&c.language) {
        return String::new();
    }
    #[expect(clippy::cast_precision_loss, reason = "a ratio for the report")]
    let ratio = c.instructions as f64 / c.bytes.max(1) as f64;
    format!("{ratio:.0}")
}

/// Builds the bench binary, symbols kept (callgrind names `counted` by them),
/// and returns its path.
fn build(run: Run, package: &str, features: &[&str], bench: &str) -> Result<PathBuf> {
    let mut command = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
    command.args(["bench", "--no-run", "--locked", "-p", package]);
    if !features.is_empty() {
        command.args(["--features", &features.join(",")]);
    }
    let text = run(command
        .args(["--bench", bench, "--message-format=json"])
        .env("CARGO_PROFILE_BENCH_STRIP", "none"))?;
    text.lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|v| v["target"]["name"] == bench)
        .find_map(|v| v["executable"].as_str().map(PathBuf::from))
        .with_context(|| format!("cargo built no `{bench}` bench binary"))
}

/// The budgets' table for the first use of each embedded dataset (#1743), and
/// the name `--language` gives it.
pub const DATASETS: &str = "datasets";

/// The budgets' table for a deploy plan's modifiers (#3401), and the name
/// `--language` gives it.
pub const MODIFIERS: &str = "modifiers";

/// A bench whose cases are counted whole, each a key of its own table of the
/// budgets: its binary lists the cases (`--list`) and runs one inside its
/// `counted` function (`--count CASE`), which callgrind's
/// `--toggle-collect=<bench>::counted` counts alone.
pub struct Table {
    /// The table, the bench's name and the name `--language` gives it.
    pub name: &'static str,
    /// The package the bench is in.
    pub package: &'static str,
    /// The features it is built with.
    pub features: &'static [&'static str],
}

/// The tables: the first use of each embedded dataset
/// (`crates/opentide-analysis/benches/datasets.rs`), and a deploy plan's
/// modifiers (`crates/opentide-compile/benches/modifiers.rs`).
pub const TABLES: [Table; 2] = [
    Table {
        name: DATASETS,
        package: "opentide-analysis",
        features: &["queries"],
    },
    Table {
        name: MODIFIERS,
        package: "opentide-compile",
        features: &[],
    },
];

/// Every case of `table`'s bench, counted `args.runs` times.
fn table_counts(
    args: &ThroughputArgs,
    table: &Table,
    scratch: &Path,
    run: Run,
) -> Result<Vec<Count>> {
    let binary = build(run, table.package, table.features, table.name)?;
    let listed = run(Command::new(&binary).arg("--list"))?;
    let cases: Vec<(&str, usize)> = listed
        .lines()
        .flat_map(|case| (0..args.runs).map(move |pass| (case, pass)))
        .collect();
    let runs = crate::parallel::in_order(&cases, |&(case, pass)| {
        count_case(run, table.name, &binary, scratch, case, pass)
    })
    .into_iter()
    .collect::<Result<Vec<_>>>()?;
    Ok(runs.into_iter().flatten().collect())
}

/// One case of the table `name` under callgrind.
fn count_case(
    run_command: Run,
    name: &str,
    binary: &Path,
    scratch: &Path,
    case: &str,
    run: usize,
) -> Result<[Count; 2]> {
    let out = scratch.join(format!("{name}.{case}.{run}.callgrind"));
    run_command(
        Command::new("valgrind")
            .arg("--tool=callgrind")
            .arg(format!("--toggle-collect={name}::counted"))
            .args(["--dump-instr=yes", "--dump-line=no", "--compress-pos=no"])
            .arg(format!("--callgrind-out-file={}", out.display()))
            .arg(binary)
            .args(["--count", case]),
    )
    .with_context(|| format!("valgrind on {name} {case} (is valgrind installed?)"))?;
    let profile =
        std::fs::read_to_string(&out).with_context(|| format!("reading {}", out.display()))?;
    let Own {
        instructions,
        allocations,
    } = own_cost(&profile, binary);
    if instructions == 0 || allocations == 0 {
        bail!(
            "{name} {case}: callgrind counted no instruction or allocation of the bench in \
             `{name}::counted` (were its symbols stripped?)"
        );
    }
    Ok([
        Count {
            language: name.to_owned(),
            key: case.to_owned(),
            instructions,
            runs: vec![instructions],
            bytes: 0,
        },
        Count {
            language: name.to_owned(),
            key: format!("{case}_allocations"),
            instructions: allocations,
            runs: vec![allocations],
            bytes: 0,
        },
    ])
}

/// One counted pass under callgrind (the bench stops on an empty input set).
fn count(
    run_command: Run,
    binary: &Path,
    scratch: &Path,
    language: &str,
    mode: &str,
    set: &str,
    run: usize,
) -> Result<[Count; 2]> {
    let out = scratch.join(format!("{language}.{mode}.{set}.{run}.callgrind"));
    let printed = run_command(
        Command::new("valgrind")
            .arg("--tool=callgrind")
            .arg("--toggle-collect=throughput::counted")
            // Each instruction's own cost line, at its absolute address: the
            // allocations are the runs of each allocator's first instruction.
            .args(["--dump-instr=yes", "--dump-line=no", "--compress-pos=no"])
            .arg(format!("--callgrind-out-file={}", out.display()))
            .arg(binary)
            .args(["--count", language, mode, set]),
    )
    .with_context(|| format!("valgrind on {language} {mode} {set} (is valgrind installed?)"))?;
    let mut numbers = printed.split_whitespace().map(str::parse::<u64>);
    let (Some(Ok(calls)), Some(Ok(bytes))) = (numbers.next(), numbers.next()) else {
        bail!("{language} {mode} {set}: the bench printed {printed:?}");
    };
    if calls == 0 {
        bail!("{language} {mode} {set}: no texts");
    }
    let profile =
        std::fs::read_to_string(&out).with_context(|| format!("reading {}", out.display()))?;
    let Own {
        instructions,
        allocations,
    } = own_cost(&profile, binary);
    if allocations == 0 {
        // Every pass allocates: none counted means the allocator's symbols no
        // longer match ALLOCATORS (another global allocator, another libc).
        bail!(
            "{language} {mode} {set}: callgrind counted no entry into {ALLOCATORS:?} \
             in `throughput::counted`"
        );
    }
    if instructions == 0 {
        bail!(
            "{language} {mode} {set}: callgrind counted nothing of the bench binary in \
             `throughput::counted` (were its symbols stripped?)"
        );
    }
    Ok([
        Count {
            language: language.to_owned(),
            key: format!("{mode}_{set}"),
            instructions,
            runs: vec![instructions],
            bytes,
        },
        Count {
            language: language.to_owned(),
            key: format!("{mode}_{set}_allocations"),
            instructions: allocations,
            runs: vec![allocations],
            bytes,
        },
    ])
}

/// What a pass costs in the bench binary's own code.
#[derive(Debug, PartialEq, Eq)]
struct Own {
    /// Its instructions.
    instructions: u64,
    /// The counted pass's entries into the allocator (`malloc`, `calloc`,
    /// `realloc` and the aligned ones), from any caller, whose own
    /// instructions are left out with glibc's: the number is exact, so an
    /// allocation more a token still shows (the module doc).
    allocations: u64,
}

/// The allocator's entry points a call into counts as an allocation.
pub const ALLOCATORS: [&str; 5] = [
    "malloc",
    "calloc",
    "realloc",
    "posix_memalign",
    "aligned_alloc",
];

/// What a callgrind profile, written with `--dump-instr=yes --dump-line=no
/// --compress-pos=no`, counts of the bench. Its instructions: every cost line
/// under an `ob=` (the object a function is in) that names `binary`, but a
/// call's inclusive cost (the line after `calls=`), which is the callee's.
/// Shared libraries (glibc's malloc and string routines, the loader) are left
/// out of the instructions: their counts move with the glibc version, the CPU
/// it picks a routine for, and the allocation order, where the bench's own
/// code counts the same on any x86-64 Linux. Its allocations: for each
/// [`ALLOCATORS`] function, the cost of its lowest address, the function's
/// first instruction, which runs once each time the function is entered,
/// whether callgrind recorded the way in as a call or as a jump (the module
/// doc). Every line at that address counts (callgrind may write a block in
/// several contexts), and a function is told apart by its object too.
///
/// glibc's own calls between its allocators count as entries too:
/// `posix_memalign` with an alignment of 16 or less, and `realloc` of a null
/// pointer, go through `malloc`. Rust's system allocator calls neither (it
/// calls `posix_memalign` only when an alignment exceeds the size, and never
/// reallocates null), so each Rust allocation is one entry.
fn own_cost(profile: &str, binary: &Path) -> Own {
    let wanted = binary.file_name();
    // Compressed names: objects and functions each have their own ids.
    let mut objects: BTreeMap<&str, &str> = BTreeMap::new();
    let mut functions: BTreeMap<&str, &str> = BTreeMap::new();
    let mut own = false;
    let mut object = "";
    let mut function = "";
    let mut after_call = false;
    // Each allocator's (object, name) lowest address with a cost, and the
    // cost of every line at that address.
    let mut entries: BTreeMap<(&str, &str), (u64, u64)> = BTreeMap::new();
    let mut cost = Own {
        instructions: 0,
        allocations: 0,
    };
    for line in profile.lines() {
        let Some((key, rest)) = line.split_once('=').filter(|(key, _)| {
            matches!(
                *key,
                "ob" | "cob" | "fn" | "cfn" | "fl" | "fi" | "fe" | "cfi" | "cfl"
            )
        }) else {
            if line.starts_with("calls=") {
                after_call = true;
            } else if line.starts_with(|c: char| c.is_ascii_digit() || matches!(c, '+' | '-' | '*'))
                && !std::mem::take(&mut after_call)
            {
                let mut fields = line.split_whitespace();
                let address = fields
                    .next()
                    .and_then(|a| a.strip_prefix("0x"))
                    .and_then(|a| u64::from_str_radix(a, 16).ok());
                let n = fields
                    .next_back()
                    .and_then(|n| n.parse::<u64>().ok())
                    .unwrap_or(0);
                if own {
                    cost.instructions += n;
                }
                if let Some(address) = address
                    && ALLOCATORS.contains(&function)
                {
                    let entry = entries.entry((object, function)).or_insert((address, 0));
                    if address < entry.0 {
                        *entry = (address, 0);
                    }
                    if address == entry.0 {
                        entry.1 += n;
                    }
                }
            }
            continue;
        };
        let names = match key {
            "ob" | "cob" => &mut objects,
            "fn" | "cfn" => &mut functions,
            _ => continue,
        };
        // `(id) name` defines a compressed name, `(id)` reuses it.
        let name = match rest.strip_prefix('(').and_then(|r| r.split_once(')')) {
            Some((id, name)) if !name.trim().is_empty() => {
                names.insert(id, name.trim());
                name.trim()
            }
            Some((id, _)) => names.get(id).copied().unwrap_or_default(),
            None => rest.trim(),
        };
        match key {
            "ob" => {
                object = name;
                own = Path::new(name).file_name() == wanted;
            }
            "fn" => function = name,
            _ => {}
        }
    }
    cost.allocations = entries.values().map(|&(_, n)| n).sum();
    cost
}

fn output(command: &mut Command) -> Result<String> {
    let out = command
        .output()
        .with_context(|| format!("running {command:?}"))?;
    if !out.status.success() {
        bail!(
            "{command:?} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(String::from_utf8(out.stdout)?)
}

type Budgets = BTreeMap<String, BTreeMap<String, u64>>;

fn read_budgets(path: &Path) -> Result<Budgets> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    parse_budgets(&text, path)
}

fn parse_budgets(text: &str, path: &Path) -> Result<Budgets> {
    toml::from_str(text).with_context(|| format!("parsing {}", path.display()))
}

fn budgets_toml(budgets: &Budgets, environment: &str) -> String {
    let mut out = String::from(
        "# What each language's passes cost (`cargo xtask throughput`, ADR 0014):\n\
         # parse alone and full analysis, over the short corpus and the external\n\
         # public rules. `<pass>` is the bench binary's own instructions in the\n\
         # counted pass (glibc and the loader left out), held within 1% (3% on\n\
         # another environment than the one below); `<pass>_allocations` its\n\
         # entries into the allocator in the counted pass, held within a few\n\
         # calls. Two tables are not languages: `[datasets]`, each embedded\n\
         # dataset's first use, and `[modifiers]`, a deploy plan's modifiers\n\
         # (#3401). Written by `cargo xtask throughput --record`, or by\n\
         # `--record-from` a check's counts, the highest of several runs, never\n\
         # by hand. Record again when a change lowers counts, or raises them on\n\
         # purpose with the reason in its PR.\n",
    );
    out.push_str(&format!("{ENVIRONMENT}{environment}\n"));
    for (language, counts) in budgets {
        out.push_str(&format!("\n[{language}]\n"));
        for (key, instructions) in counts {
            out.push_str(&format!("{key} = {instructions}\n"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_bench_binary_s_own_cost_is_counted() {
        // A call's inclusive cost (after `calls=`) is the callee's, and a
        // compressed object name, `(id)`, is the one its id was given.
        let profile = "\
events: Ir
ob=(1) /usr/lib/x86_64-linux-gnu/libc.so.6
fn=(1) malloc
0xad750 500
ob=(2) /work/target/release/deps/throughput-abc
fn=(2) throughput::counted
0x1000 7
0x1004 3
cob=(1)
cfn=(1)
calls=2 0xad750
0x1008 500
ob=(1)
fn=(1)
0xad760 200
ob=(2)
fn=(3) opentide_kql::analyze
0x2000 11
cob=(1)
cfn=(4) realloc
calls=5 0xae1a0
0x2004 40
totals: 761
";
        let binary = Path::new("/elsewhere/throughput-abc");
        let own = own_cost(profile, binary);
        assert_eq!(own.instructions, 7 + 3 + 11);
        // No cost line of realloc's own: it ran in no counted pass.
        assert_eq!(own.allocations, 500);
    }

    #[test]
    fn an_allocation_is_an_entry_however_callgrind_recorded_the_way_in() {
        // The same pass, twice: malloc entered 6 times, its first instruction
        // (the lowest address, 0xad750) run 6 times, its loop 9. In the
        // second, callgrind recorded two of the entries, which came through
        // `__rust_alloc`'s tail jump, as calls of their own (#1624): the arcs
        // add up to 8, the entries stay 6.
        let entries = "\
ob=(1) /usr/lib/x86_64-linux-gnu/libc.so.6
fn=(1) malloc
0xad760 9
0xad750 6
fn=(2) realloc
0xae1a0 4
0xae1b0 4
ob=(2) /work/throughput-abc
fn=(3) throughput::counted
0x1000 7
cob=(1)
cfn=(1)
calls=6 0xad750
0x1004 30
";
        let jumps = "\
ob=(1) /usr/lib/x86_64-linux-gnu/libc.so.6
fn=(1) malloc
0xad760 9
0xad750 6
fn=(2) realloc
0xae1a0 4
0xae1b0 4
ob=(2) /work/throughput-abc
fn=(3) throughput::counted
0x1000 7
cob=(1)
cfn=(1)
calls=6 0xad750
0x1004 30
fn=(4) __rust_alloc
cob=(1)
cfn=(1)
calls=2 0xad750
0x3000 10
";
        let binary = Path::new("/elsewhere/throughput-abc");
        assert_eq!(own_cost(entries, binary).allocations, 6 + 4);
        assert_eq!(own_cost(jumps, binary).allocations, 6 + 4);
    }

    #[test]
    fn an_entry_is_summed_over_its_blocks_and_kept_to_its_object() {
        // malloc's first instruction written in two blocks (3 + 2 entries),
        // and another object's `malloc` at a lower address, which is not
        // libc's entry and does not replace it.
        let profile = "\
ob=(1) /usr/lib/x86_64-linux-gnu/libc.so.6
fn=(1) malloc
0xad750 3
0xad760 8
ob=(2) /usr/lib/libother.so
fn=(1)
0x100 7
0x104 7
ob=(1)
fn=(1)
0xad750 2
";
        let binary = Path::new("/elsewhere/throughput-abc");
        assert_eq!(own_cost(profile, binary).allocations, 3 + 2 + 7);
    }

    #[test]
    fn a_count_is_within_over_or_under_its_budget() {
        assert_eq!(verdict(1_000, 1_000, TOLERANCE), Verdict::Within);
        assert_eq!(verdict(1_029, 1_000, TOLERANCE), Verdict::Within);
        assert_eq!(verdict(1_031, 1_000, TOLERANCE), Verdict::Over);
        assert_eq!(verdict(969, 1_000, TOLERANCE), Verdict::Under);
        // Allocator calls: within 2 of a small budget, 0.1% of a larger one.
        let allocations = "parse_corpus_allocations";
        let t = TOLERANCE;
        assert_eq!(judge(allocations, 1_002, 1_000, t), Verdict::Within);
        assert_eq!(judge(allocations, 1_003, 1_000, t), Verdict::Over);
        assert_eq!(judge(allocations, 998, 1_000, t), Verdict::Within);
        assert_eq!(judge(allocations, 997, 1_000, t), Verdict::Under);
        assert_eq!(judge(allocations, 2_996, 2_999, t), Verdict::Under);
        assert_eq!(judge(allocations, 2_997, 2_999, t), Verdict::Within);
        assert_eq!(judge(allocations, 3_001, 2_999, t), Verdict::Within);
        assert_eq!(judge(allocations, 3_002, 2_999, t), Verdict::Over);
        assert_eq!(judge(allocations, 3_003, 3_000, t), Verdict::Within);
        assert_eq!(judge(allocations, 3_004, 3_000, t), Verdict::Over);
        assert_eq!(judge(allocations, 585_372, 585_292, t), Verdict::Within);
        assert_eq!(judge(allocations, 585_877, 585_292, t), Verdict::Within);
        assert_eq!(judge(allocations, 585_878, 585_292, t), Verdict::Over);
        assert_eq!(judge(allocations, 584_707, 585_292, t), Verdict::Within);
        assert_eq!(judge(allocations, 584_706, 585_292, t), Verdict::Under);
        // Instructions: within the band given.
        assert_eq!(judge("parse_corpus", 1_029, 1_000, t), Verdict::Within);
        assert_eq!(judge("parse_corpus", 1_031, 1_000, t), Verdict::Over);
        assert_eq!(change("parse_corpus_allocations", 220_053, 219_819), "+234");
        assert_eq!(change("parse_corpus", 1_050, 1_000), "+5.0%");
    }

    #[test]
    fn a_pinned_check_holds_the_band_the_drift_check_reads_both_ways() {
        // Where the budgets were recorded the band is DRIFT_TOLERANCE (1%):
        // the nightly's threshold, so a count the drift check would flag
        // three pushes on is refused in the pull request that moved it.
        let env = "valgrind-3.22.0, glibc 2.39, x86_64";
        let pinned = tolerance_for(Some(env), env);
        assert!((pinned - DRIFT_TOLERANCE).abs() < f64::EPSILON);
        assert_eq!(judge("parse_corpus", 1_010, 1_000, pinned), Verdict::Within);
        assert_eq!(judge("parse_corpus", 1_011, 1_000, pinned), Verdict::Over);
        assert_eq!(judge("parse_corpus", 990, 1_000, pinned), Verdict::Within);
        assert_eq!(judge("parse_corpus", 989, 1_000, pinned), Verdict::Under);
        // A gain is to record, whatever its size: the check asks and passes.
        assert_eq!(judge("parse_corpus", 500, 1_000, pinned), Verdict::Under);
        assert!(!judge("parse_corpus", 500, 1_000, pinned).fails());
        assert!(judge("parse_corpus", 1_020, 1_000, pinned).fails());
        assert!(!judge("parse_corpus", 1_005, 1_000, pinned).fails());
        assert!(Verdict::Missing.fails());
        // Elsewhere (another valgrind or glibc, or no environment named) 3%.
        for recorded in [Some("valgrind-3.26.0, glibc 2.43, x86_64"), None] {
            let wide = tolerance_for(recorded, env);
            assert!((wide - TOLERANCE).abs() < f64::EPSILON);
            assert_eq!(judge("parse_corpus", 1_029, 1_000, wide), Verdict::Within);
            assert_eq!(judge("parse_corpus", 969, 1_000, wide), Verdict::Under);
        }
    }

    /// `check` against a budgets file recorded at 1_000 instructions here.
    fn checked(instructions: u64, check: bool) -> bool {
        let env = "valgrind-3.22.0, glibc 2.39, x86_64";
        let dir = tempfile::tempdir().expect("tempdir");
        let file = dir.path().join("instructions.toml");
        let mut budgets = Budgets::new();
        budgets
            .entry("kql".into())
            .or_default()
            .insert("parse_corpus".into(), 1_000);
        std::fs::write(&file, budgets_toml(&budgets, env)).expect("write");
        let args = ThroughputArgs {
            check,
            record: false,
            record_from: None,
            budgets: file,
            languages: vec!["kql".into()],
            runs: 1,
        };
        let counts = [Count {
            language: "kql".into(),
            key: "parse_corpus".into(),
            instructions,
            runs: vec![instructions],
            bytes: 1,
        }];
        super::check(&args, &counts, env).expect("check")
    }

    #[test]
    fn check_fails_a_rise_when_asked_to_and_a_fall_never() {
        assert!(checked(1_000, true));
        assert!(checked(1_009, true));
        assert!(checked(991, true));
        // Over by more than 1%: the check fails. Under: a notice, so a gain
        // that merged unrecorded fails no later pull request; the nightly's
        // drift check reports it until it is recorded.
        assert!(!checked(1_011, true));
        assert!(checked(900, true));
        assert!(checked(500, true));
        // Without --check the table is only printed.
        assert!(checked(1_011, false));
        assert!(checked(500, false));
    }

    #[test]
    fn the_counts_the_nightly_flagged_on_2026_12_08_leave_the_pull_request_band() {
        // The drift check's table of job 147124278217 (change from budget, in
        // percent, over a budget of 1_000_000): every one stayed inside 3% or
        // was not named when it merged. Each is named now, and a rise fails.
        let env = "valgrind-3.22.0, glibc 2.39, x86_64";
        let pinned = tolerance_for(Some(env), env);
        for (pass, change) in [
            ("datadog parse_corpus", -51.68),
            ("datadog analyze_corpus", -53.28),
            ("exabeam parse_corpus", -46.30),
            ("kuery analyze_corpus", -57.53),
            ("cql parse_corpus", -24.68),
            ("eql parse_corpus", -6.41),
            ("yara parse_corpus", -2.43),
            ("eql analyze_external", 1.39),
            ("yaral parse_external", 1.98),
        ] {
            #[expect(
                clippy::cast_possible_truncation,
                clippy::cast_sign_loss,
                reason = "a test count"
            )]
            let count = (1_000_000.0 * (1.0 + change / 100.0)) as u64;
            let expected = if change > 0.0 {
                Verdict::Over
            } else {
                Verdict::Under
            };
            let verdict = judge("parse_corpus", count, 1_000_000, pinned);
            assert_eq!(verdict, expected, "{pass} {change}%");
            assert_eq!(verdict.fails(), change > 0.0, "{pass} {change}%");
        }
    }

    #[test]
    fn a_gain_alone_is_a_notice() {
        let count = Count {
            language: "kql".into(),
            key: "parse_corpus".into(),
            instructions: 900,
            runs: vec![900],
            bytes: 1,
        };
        assert_eq!(
            gain(&count, Verdict::Under, "-10.0%").as_deref(),
            Some(
                "::notice::throughput: kql parse_corpus is under its budget (-10.0%): a gain to \
                 record (docs/engine/THROUGHPUT.md, \"Record the budgets\")"
            )
        );
        for quiet in [Verdict::Within, Verdict::Over, Verdict::Missing] {
            assert_eq!(gain(&count, quiet, "+0.0%"), None);
        }
    }

    #[test]
    fn a_verdict_names_itself_in_the_table() {
        assert_eq!(Verdict::Within.mark(), "");
        assert_eq!(Verdict::Over.mark(), "**over**");
        assert_eq!(Verdict::Under.mark(), "**under: record again**");
        assert_eq!(Verdict::Missing.mark(), "**no budget**");
    }

    #[test]
    fn the_counts_file_holds_each_count_beside_its_budget_and_its_runs() {
        let count = |language: &str, key: &str, runs: &[u64]| Count {
            language: language.into(),
            key: key.into(),
            instructions: runs.iter().copied().min().unwrap_or_default(),
            runs: runs.to_vec(),
            bytes: 1,
        };
        let counts = [
            count("esql", "parse_corpus", &[1_030, 1_026, 1_027]),
            count("esql", "parse_corpus_allocations", &[40, 40, 40]),
            count("kql", "parse_corpus", &[5, 6, 7]),
        ];
        let mut budgets = Budgets::new();
        budgets.entry("esql".into()).or_default().extend([
            ("parse_corpus".into(), 1_000),
            ("parse_corpus_allocations".into(), 41),
        ]);
        let languages = ["esql".to_owned(), "kql".to_owned()];
        let text = counts_json(&counts, &budgets, "valgrind-3.22.0", "abc123", &languages);
        assert!(text.ends_with("}\n"));
        let document: serde_json::Value = serde_json::from_str(&text).expect("json");
        assert_eq!(document["schema"], COUNTS_SCHEMA);
        assert_eq!(document["environment"], "valgrind-3.22.0");
        assert_eq!(document["sha"], "abc123");
        assert_eq!(document["languages"], serde_json::json!(["esql", "kql"]));
        // kql has no budget: a null one, which the drift check skips and a
        // record writes.
        assert_eq!(
            document["rows"],
            serde_json::json!([
                {"language": "esql", "key": "parse_corpus", "count": 1_026,
                 "runs": [1_030, 1_026, 1_027], "budget": 1_000},
                {"language": "esql", "key": "parse_corpus_allocations", "count": 40,
                 "runs": [40, 40, 40], "budget": 41},
                {"language": "kql", "key": "parse_corpus", "count": 5,
                 "runs": [5, 6, 7], "budget": null},
            ])
        );
    }

    const PINNED: &str = "valgrind-3.22.0, glibc 2.39, x86_64";

    /// A check's counts, as `counts_json` writes them: (language, key, runs).
    fn counted(rows: &[(&str, &str, &[u64])], languages: &[&str], environment: &str) -> String {
        let counts: Vec<Count> = rows
            .iter()
            .map(|(language, key, runs)| Count {
                language: (*language).to_owned(),
                key: (*key).to_owned(),
                instructions: runs.iter().copied().min().unwrap_or_default(),
                runs: runs.to_vec(),
                bytes: 1,
            })
            .collect();
        let languages: Vec<String> = languages.iter().map(|l| (*l).to_owned()).collect();
        counts_json(&counts, &Budgets::new(), environment, "f00d", &languages)
    }

    /// A budgets file recorded on `PINNED`: kql's old budgets and a language
    /// the counts no longer have.
    fn pinned_budgets(dir: &Path) -> PathBuf {
        let file = dir.join("instructions.toml");
        let mut budgets = Budgets::new();
        budgets
            .entry("kql".into())
            .or_default()
            .extend([("parse_corpus".into(), 500), ("analyze_corpus".into(), 900)]);
        budgets
            .entry("gone".into())
            .or_default()
            .insert("parse_corpus".into(), 7);
        std::fs::write(&file, budgets_toml(&budgets, PINNED)).expect("write");
        file
    }

    fn from(budgets: &Path, counts: &Path, languages: &[&str]) -> ThroughputArgs {
        ThroughputArgs {
            check: false,
            record: false,
            record_from: Some(counts.to_owned()),
            budgets: budgets.to_owned(),
            languages: languages.iter().map(|l| (*l).to_owned()).collect(),
            runs: RUNS,
        }
    }

    /// Records `counts` (a file's text) into a fresh pinned budgets file:
    /// the error, or the file written.
    fn record_counts(text: &str, languages: &[&str]) -> Result<String, String> {
        let dir = tempfile::tempdir().expect("tempdir");
        let budgets = pinned_budgets(dir.path());
        let before = std::fs::read_to_string(&budgets).expect("budgets");
        let counts = dir.path().join("counts.json");
        std::fs::write(&counts, text).expect("write");
        match record_from(&from(&budgets, &counts, languages), &counts) {
            Ok(()) => Ok(std::fs::read_to_string(&budgets).expect("budgets")),
            Err(error) => {
                // A refused record leaves the budgets as they were.
                assert_eq!(std::fs::read_to_string(&budgets).expect("budgets"), before);
                Err(format!("{error:#}"))
            }
        }
    }

    /// The budgets file a record of `rows` writes on `PINNED`.
    fn budgets_of(rows: &[(&str, &str, u64)]) -> String {
        let mut budgets = Budgets::new();
        for (language, key, budget) in rows {
            budgets
                .entry((*language).to_owned())
                .or_default()
                .insert((*key).to_owned(), *budget);
        }
        budgets_toml(&budgets, PINNED)
    }

    #[test]
    fn a_record_from_counts_writes_each_pass_s_highest_run_anew() {
        // The highest of three runs wherever it ran (last, first, middle);
        // a pass with no budget yet is recorded; a language the counts lack
        // goes from the file, as a whole `--record` drops it.
        let counts = counted(
            &[
                ("kql", "parse_corpus", &[100, 101, 102]),
                ("kql", "parse_corpus_allocations", &[30, 30, 30]),
                ("kql", "analyze_corpus", &[205, 200, 201]),
                ("modifiers", "deploy-plan", &[9, 11, 10]),
            ],
            &[],
            PINNED,
        );
        assert_eq!(
            record_counts(&counts, &[]),
            Ok(budgets_of(&[
                ("kql", "analyze_corpus", 205),
                ("kql", "parse_corpus", 102),
                ("kql", "parse_corpus_allocations", 30),
                ("modifiers", "deploy-plan", 11),
            ]))
        );
    }

    #[test]
    fn a_record_from_a_language_merges_it_into_the_budgets() {
        let counts = counted(
            &[
                ("kql", "parse_corpus", &[100, 101, 102]),
                ("spl", "parse_corpus", &[40, 41, 42]),
            ],
            &[],
            PINNED,
        );
        // kql's counted pass rewritten, its other budget and `gone` kept,
        // spl not recorded: as `--record --language kql` merges.
        assert_eq!(
            record_counts(&counts, &["kql"]),
            Ok(budgets_of(&[
                ("gone", "parse_corpus", 7),
                ("kql", "analyze_corpus", 900),
                ("kql", "parse_corpus", 102),
            ]))
        );
    }

    #[test]
    fn a_record_from_reads_a_check_s_job_log() {
        // `gh run view --log` puts the job's and the step's names and a
        // timestamp before each line; the log has other lines around.
        let document = counted(&[("kql", "parse_corpus", &[100, 101, 102])], &[], PINNED);
        let mut log = String::from(
            "Throughput (instructions)\tInstruction counts\t2026-12-16T05:12:34.1Z | kql | \
             parse_corpus | 100 | 1 | 500 | -80.0% **under: record again** |\n",
        );
        for line in counts_log(&document).lines() {
            log.push_str("Throughput (instructions)\tInstruction counts\t2026-12-16T05:12:34.2Z ");
            log.push_str(line);
            log.push('\n');
        }
        log.push_str("Throughput (instructions)\tPost job\t2026-12-16T05:12:35.0Z done\n");
        assert_eq!(
            record_counts(&log, &[]),
            Ok(budgets_of(&[("kql", "parse_corpus", 102)]))
        );
    }

    #[test]
    fn the_counts_are_left_in_the_folder_as_given() {
        let dir = tempfile::tempdir().expect("tempdir");
        write_counts(dir.path(), "{\"rows\": []}\n");
        assert_eq!(
            std::fs::read_to_string(dir.path().join(COUNTS_FILE)).expect("counts"),
            "{\"rows\": []}\n"
        );
        // A folder that is not there: nothing is written, nothing panics.
        write_counts(&dir.path().join("absent"), "x");
        assert!(!dir.path().join("absent").exists());
    }

    #[test]
    fn a_record_from_reads_the_counts_in_a_downloaded_artifact() {
        let dir = tempfile::tempdir().expect("tempdir");
        let budgets = pinned_budgets(dir.path());
        let artifact = dir.path().join("throughput-profiles");
        std::fs::create_dir_all(&artifact).expect("mkdir");
        std::fs::write(
            artifact.join(COUNTS_FILE),
            counted(&[("kql", "parse_corpus", &[100, 101, 102])], &[], PINNED),
        )
        .expect("write");
        // Through `run`, which counts nothing for it.
        let args = from(&budgets, &artifact, &[]);
        assert!(run(&args, dir.path(), &|_| panic!("counted")).expect("record"));
        assert_eq!(
            std::fs::read_to_string(&budgets).expect("budgets"),
            budgets_of(&[("kql", "parse_corpus", 102)])
        );
    }

    #[test]
    fn a_record_from_counts_of_another_environment_is_refused() {
        let elsewhere = "valgrind-3.26.0, glibc 2.43, x86_64";
        let counts = counted(&[("kql", "parse_corpus", &[1, 2, 3])], &[], elsewhere);
        assert_eq!(
            record_counts(&counts, &[]),
            Err(format!(
                "the counts were taken on {elsewhere}, the budgets are recorded on {PINNED}: \
                 count on the pinned image (ci.yml's `throughput` job)"
            ))
        );
    }

    #[test]
    fn a_record_from_needs_a_budgets_file_that_names_its_environment() {
        let dir = tempfile::tempdir().expect("tempdir");
        let counts = dir.path().join("counts.json");
        std::fs::write(
            &counts,
            counted(&[("kql", "parse_corpus", &[1, 2, 3])], &[], PINNED),
        )
        .expect("write");
        let unnamed = dir.path().join("unnamed.toml");
        std::fs::write(&unnamed, "[kql]\nparse_corpus = 1\n").expect("write");
        let error = record_from(&from(&unnamed, &counts, &[]), &counts).expect_err("unnamed");
        assert_eq!(
            error.to_string(),
            format!(
                "{} names no environment to hold the counts to: record on the pinned image \
                 with `--record`",
                unnamed.display()
            )
        );
        let missing = dir.path().join("missing.toml");
        let error = record_from(&from(&missing, &counts, &[]), &counts).expect_err("missing");
        assert_eq!(
            error.to_string(),
            format!(
                "reading {}, whose environment line the counts must match",
                missing.display()
            )
        );
        assert!(!missing.exists());
    }

    #[test]
    fn a_record_from_counts_of_some_languages_must_name_them() {
        let counts = counted(&[("kql", "parse_corpus", &[1, 2, 3])], &["kql"], PINNED);
        assert_eq!(
            record_counts(&counts, &[]),
            Err("the counts are of kql alone: record them with `--language`".to_owned())
        );
        assert_eq!(
            record_counts(&counts, &["kql"]),
            Ok(budgets_of(&[
                ("gone", "parse_corpus", 7),
                ("kql", "analyze_corpus", 900),
                ("kql", "parse_corpus", 3),
            ]))
        );
        assert_eq!(
            record_counts(&counts, &["kql", "spl"]),
            Err("the counts have no \"spl\"".to_owned())
        );
    }

    #[test]
    fn a_record_from_takes_the_runs_a_record_counts() {
        // Two runs where a record counts three: not the highest of three.
        let two = counted(&[("kql", "parse_corpus", &[1, 2])], &[], PINNED);
        assert_eq!(
            record_counts(&two, &[]),
            Err("kql parse_corpus: 2 runs, a record takes the highest of 3 (`--runs`)".to_owned())
        );
        let four = counted(&[("kql", "parse_corpus", &[1, 2, 3, 4])], &[], PINNED);
        assert_eq!(
            record_counts(&four, &[]),
            Err("kql parse_corpus: 4 runs, a record takes the highest of 3 (`--runs`)".to_owned())
        );
        // A count that is not the lowest of its runs is not a check's.
        let edited = counted(&[("kql", "parse_corpus", &[5, 6, 7])], &[], PINNED)
            .replace("\"count\": 5", "\"count\": 6");
        assert_eq!(
            record_counts(&edited, &[]),
            Err(
                "kql parse_corpus: the count 6 is not the lowest of its runs [5, 6, 7], as a \
                 check writes it"
                    .to_owned()
            )
        );
    }

    #[test]
    fn a_record_from_refuses_counts_it_cannot_read() {
        // Another schema.
        let other = counted(&[("kql", "parse_corpus", &[1, 2, 3])], &[], PINNED)
            .replace("\"schema\": 1", "\"schema\": 2");
        let error = record_counts(&other, &[]).expect_err("schema");
        assert!(
            error.ends_with("counts.json: counts of schema 2, this xtask reads 1"),
            "{error}"
        );
        // A check's counts from before the runs were kept.
        let old = r#"{"schema": 1, "environment": "x", "sha": "", "rows": [
            {"language": "kql", "key": "parse_corpus", "count": 1, "budget": 1}]}"#;
        let error = record_counts(old, &[]).expect_err("old");
        assert!(
            error.contains("(a check before `--record-from` wrote no runs: count again): "),
            "{error}"
        );
        // No rows at all.
        let none = counted(&[], &[], PINNED);
        let error = record_counts(&none, &[]).expect_err("empty");
        assert!(error.ends_with("counts.json: no counts"), "{error}");
    }

    #[test]
    fn the_logged_counts_are_each_line_after_the_marker_in_a_group() {
        assert_eq!(
            counts_log("{\n  \"rows\": []\n}\n"),
            "::group::The counts, for `cargo xtask throughput --record-from` (this log)\n\
             throughput-counts| {\n\
             throughput-counts|   \"rows\": []\n\
             throughput-counts| }\n\
             ::endgroup::\n"
        );
    }

    #[test]
    fn a_check_logs_its_counts_on_github_actions_alone() {
        assert!(logs_counts(Some("true".as_ref())));
        assert!(!logs_counts(Some("false".as_ref())));
        assert!(!logs_counts(None));
    }

    #[test]
    fn a_record_from_conflicts_with_counting() {
        #[derive(clap::Parser)]
        struct Cli {
            #[command(flatten)]
            args: ThroughputArgs,
        }
        let parse = |argv: &[&str]| <Cli as clap::Parser>::try_parse_from(argv);
        let ok = parse(&["xtask", "--record-from", "c.json", "--language", "kql"]).expect("ok");
        assert_eq!(ok.args.record_from, Some(PathBuf::from("c.json")));
        assert!(!ok.args.check && !ok.args.record);
        for other in ["--check", "--record"] {
            let error = parse(&["xtask", "--record-from", "c.json", other])
                .err()
                .expect("a conflict");
            assert_eq!(error.kind(), clap::error::ErrorKind::ArgumentConflict);
        }
    }

    #[test]
    fn the_committed_budgets_are_as_a_record_writes_them() {
        // Its comments, its layout, its order: what `--record` and
        // `--record-from` write, so no number in it was typed by hand into a
        // file a record would not have written.
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/bench/instructions.toml");
        let text = std::fs::read_to_string(&path).expect("budgets");
        let environment = recorded_environment(&text).expect("an environment line");
        let budgets = parse_budgets(&text, &path).expect("budgets");
        assert_eq!(budgets_toml(&budgets, &environment), text);
    }

    #[test]
    fn recorded_budgets_read_back() {
        let mut written: BTreeMap<String, BTreeMap<String, u64>> = BTreeMap::new();
        written
            .entry("kql".into())
            .or_default()
            .extend([("parse_corpus".into(), 7), ("analyze_corpus".into(), 9)]);
        written
            .entry("eql".into())
            .or_default()
            .insert("parse_corpus".into(), 3);
        let budgets: BTreeMap<String, BTreeMap<String, u64>> = toml::from_str(&budgets_toml(
            &written,
            "valgrind-3.22.0, glibc 2.39, x86_64",
        ))
        .expect("budgets");
        assert_eq!(budgets, written);
        assert_eq!(
            recorded_environment(&budgets_toml(&written, "here")).as_deref(),
            Some("here")
        );
    }

    /// Stands in for cargo, the bench binaries and valgrind, and keeps every
    /// command it was given. A bench binary is `/fake/<bench>`; its `--list`
    /// is `lists`'s; valgrind writes a profile that counts `100 + 10 * run`
    /// instructions and `3` allocations, and prints the language passes'
    /// `calls bytes` (`2 50`).
    struct Fake {
        commands: std::sync::Mutex<Vec<Vec<String>>>,
    }

    impl Fake {
        fn new() -> Self {
            Self {
                commands: std::sync::Mutex::new(Vec::new()),
            }
        }

        fn run(&self, command: &mut Command) -> Result<String> {
            let program = command.get_program().to_string_lossy().into_owned();
            let args: Vec<String> = command
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            let mut line = vec![program.clone()];
            line.extend(args.iter().cloned());
            self.commands.lock().expect("lock").push(line);
            if args.first().map(String::as_str) == Some("bench") {
                let at = args.iter().position(|a| a == "--bench").expect("--bench");
                let bench = &args[at + 1];
                return Ok(format!(
                    "{{\"reason\":\"compiler-artifact\",\"target\":{{\"name\":\"other\"}},\"executable\":\"/fake/other\"}}\n\
                     not json\n\
                     {{\"reason\":\"compiler-artifact\",\"target\":{{\"name\":\"{bench}\"}},\"executable\":\"/fake/{bench}\"}}\n"
                ));
            }
            if let Some(bench) = program.strip_prefix("/fake/") {
                assert_eq!(args, ["--list"]);
                return Ok(match bench {
                    "throughput" => "kql\nspl\n",
                    "datasets" => "attack\n",
                    "modifiers" => "deploy-plan\n",
                    other => bail!("no bench {other}"),
                }
                .to_owned());
            }
            if program == "valgrind" {
                let out = args
                    .iter()
                    .find_map(|a| a.strip_prefix("--callgrind-out-file="))
                    .expect("an output file");
                let binary = args
                    .iter()
                    .find(|a| a.starts_with("/fake/"))
                    .expect("the bench");
                let run: u64 = out
                    .trim_end_matches(".callgrind")
                    .rsplit('.')
                    .next()
                    .and_then(|r| r.parse().ok())
                    .expect("the run");
                std::fs::write(
                    out,
                    format!(
                        "events: Ir\nob=(1) /usr/lib/libc.so.6\nfn=(1) malloc\n0xad750 3\n\
                         ob=(2) {binary}\nfn=(2) counted\n0x1000 {}\n",
                        100 + 10 * run
                    ),
                )?;
                return Ok(if binary == "/fake/throughput" {
                    "2 50\n".to_owned()
                } else {
                    String::new()
                });
            }
            bail!("unexpected command {program} {args:?}")
        }

        /// The packages built, each with its features.
        fn built(&self) -> Vec<String> {
            self.commands
                .lock()
                .expect("lock")
                .iter()
                .filter(|c| c.get(1).map(String::as_str) == Some("bench"))
                .map(|c| c[2..].join(" "))
                .collect()
        }
    }

    fn args(languages: &[&str], record: bool) -> ThroughputArgs {
        ThroughputArgs {
            check: !record,
            record,
            record_from: None,
            budgets: PathBuf::from("unused.toml"),
            languages: languages.iter().map(|l| (*l).to_owned()).collect(),
            runs: 2,
        }
    }

    /// (language, key, instructions) of each count, sorted.
    fn rows(counts: &[Count]) -> Vec<(String, String, u64)> {
        let mut rows: Vec<_> = counts
            .iter()
            .map(|c| (c.language.clone(), c.key.clone(), c.instructions))
            .collect();
        rows.sort();
        rows
    }

    #[test]
    fn every_language_and_table_is_counted_when_none_is_named() {
        let fake = Fake::new();
        let dir = tempfile::tempdir().expect("tempdir");
        let profiles = dir.path().join("profiles");
        std::fs::create_dir_all(&profiles).expect("mkdir");
        std::fs::write(profiles.join("stale"), "").expect("write");
        let counts = counts(&args(&[], false), &profiles, &|c| fake.run(c)).expect("counts");
        let rows = rows(&counts);
        let mut expected = Vec::new();
        for language in ["kql", "spl"] {
            for mode in MODES {
                for set in SETS {
                    // The lowest of the two runs: 100 and 110 instructions.
                    expected.push((language.to_owned(), format!("{mode}_{set}"), 100));
                    expected.push((language.to_owned(), format!("{mode}_{set}_allocations"), 3));
                }
            }
        }
        expected.push(("datasets".to_owned(), "attack".to_owned(), 100));
        expected.push(("datasets".to_owned(), "attack_allocations".to_owned(), 3));
        expected.push(("modifiers".to_owned(), "deploy-plan".to_owned(), 100));
        expected.push((
            "modifiers".to_owned(),
            "deploy-plan_allocations".to_owned(),
            3,
        ));
        expected.sort();
        assert_eq!(rows, expected);
        // Each bench built once, from its package, with its features, symbols kept.
        assert_eq!(
            fake.built(),
            [
                "--no-run --locked -p opentide-analysis --features queries --bench throughput --message-format=json",
                "--no-run --locked -p opentide-analysis --features queries --bench datasets --message-format=json",
                "--no-run --locked -p opentide-compile --bench modifiers --message-format=json",
            ]
        );
        // The language passes report their bytes; the profiles were cleared.
        assert!(
            counts
                .iter()
                .all(|c| c.bytes == if is_table(&c.language) { 0 } else { 50 })
        );
        // Every run kept, in the order they ran, for `--record-from`.
        for c in &counts {
            let runs: &[u64] = if c.key.ends_with("_allocations") {
                &[3, 3]
            } else {
                &[100, 110]
            };
            assert_eq!(c.runs, runs, "{} {}", c.language, c.key);
        }
        assert!(!profiles.join("stale").exists());
        assert!(profiles.join("modifiers.deploy-plan.1.callgrind").exists());
    }

    #[test]
    fn a_record_keeps_the_highest_run() {
        let fake = Fake::new();
        let dir = tempfile::tempdir().expect("tempdir");
        let counts =
            counts(&args(&["modifiers"], true), dir.path(), &|c| fake.run(c)).expect("counts");
        assert_eq!(
            rows(&counts),
            [
                ("modifiers".to_owned(), "deploy-plan".to_owned(), 110),
                (
                    "modifiers".to_owned(),
                    "deploy-plan_allocations".to_owned(),
                    3
                ),
            ]
        );
        assert_eq!(
            counts.iter().map(|c| c.runs.clone()).collect::<Vec<_>>(),
            [vec![100, 110], vec![3, 3]]
        );
    }

    #[test]
    fn a_named_table_counts_that_table_alone() {
        let fake = Fake::new();
        let dir = tempfile::tempdir().expect("tempdir");
        let counts =
            counts(&args(&["modifiers"], false), dir.path(), &|c| fake.run(c)).expect("counts");
        let languages: std::collections::BTreeSet<_> =
            counts.iter().map(|c| c.language.as_str()).collect();
        assert_eq!(languages.into_iter().collect::<Vec<_>>(), ["modifiers"]);
    }

    #[test]
    fn a_named_language_counts_that_language_alone() {
        let fake = Fake::new();
        let dir = tempfile::tempdir().expect("tempdir");
        let counts = counts(&args(&["spl"], false), dir.path(), &|c| fake.run(c)).expect("counts");
        let languages: std::collections::BTreeSet<_> =
            counts.iter().map(|c| c.language.as_str()).collect();
        assert_eq!(languages.into_iter().collect::<Vec<_>>(), ["spl"]);
        assert_eq!(counts.len(), MODES.len() * SETS.len() * 2);
        // No table's bench is built.
        assert_eq!(fake.built().len(), 1);
    }

    #[test]
    fn an_unknown_language_is_refused_naming_the_tables() {
        let fake = Fake::new();
        let dir = tempfile::tempdir().expect("tempdir");
        let error = counts(&args(&["cobol"], false), dir.path(), &|c| fake.run(c))
            .expect_err("unknown")
            .to_string();
        assert_eq!(
            error,
            "unknown language \"cobol\": the bench lists kql, spl, and the tables `datasets`, `modifiers`"
        );
    }

    #[test]
    fn a_build_without_the_bench_binary_fails() {
        let fake = |_: &mut Command| {
            Ok("{\"target\":{\"name\":\"other\"},\"executable\":\"/x\"}\n".to_owned())
        };
        let error = build(&fake, "opentide-compile", &[], "modifiers")
            .expect_err("no binary")
            .to_string();
        assert_eq!(error, "cargo built no `modifiers` bench binary");
    }

    #[test]
    fn the_tables_are_not_languages() {
        assert!(is_table("datasets"));
        assert!(is_table("modifiers"));
        assert!(!is_table("kql"));
    }

    #[test]
    fn per_byte_is_shown_for_a_language_pass_alone() {
        let count = |language: &str, key: &str| Count {
            language: language.to_owned(),
            key: key.to_owned(),
            instructions: 1000,
            runs: vec![1000],
            bytes: 8,
        };
        assert_eq!(per_byte(&count("kql", "parse_corpus")), "125");
        assert_eq!(per_byte(&count("kql", "parse_corpus_allocations")), "");
        assert_eq!(per_byte(&count("modifiers", "deploy-plan")), "");
        assert_eq!(
            per_byte(&Count {
                bytes: 0,
                ..count("kql", "parse_corpus")
            }),
            "1000"
        );
    }

    #[test]
    fn a_record_is_then_within_its_budgets_and_a_check_finds_a_change() {
        let fake = Fake::new();
        let dir = tempfile::tempdir().expect("tempdir");
        let budgets = dir.path().join("instructions.toml");
        let profiles = dir.path().join("profiles");
        let ask = |record: bool, runs: usize| ThroughputArgs {
            budgets: budgets.clone(),
            runs,
            ..args(&["modifiers"], record)
        };
        // Recorded from one run: 100 instructions, then checked against it.
        assert!(run(&ask(true, 1), &profiles, &|c| fake.run(c)).expect("record"));
        let written = std::fs::read_to_string(&budgets).expect("budgets");
        assert!(written.contains("[modifiers]\ndeploy-plan = 100\ndeploy-plan_allocations = 3\n"));
        assert!(run(&ask(false, 1), &profiles, &|c| fake.run(c)).expect("check"));
        // Recorded from two runs, the highest (110): one run's 100 is 9% under,
        // a gain, which passes.
        assert!(run(&ask(true, 2), &profiles, &|c| fake.run(c)).expect("record"));
        let recorded = std::fs::read_to_string(&budgets).expect("budgets");
        assert!(recorded.contains("deploy-plan = 110\n"));
        assert!(run(&ask(false, 1), &profiles, &|c| fake.run(c)).expect("check"));
        // Against a budget of 90 it is 11% over.
        let lower = written.replace("deploy-plan = 100\n", "deploy-plan = 90\n");
        std::fs::write(&budgets, lower).expect("write");
        assert!(!run(&ask(false, 1), &profiles, &|c| fake.run(c)).expect("check"));
    }

    #[test]
    fn a_check_without_budgets_stops_before_counting_and_exits_2() {
        let dir = tempfile::tempdir().expect("tempdir");
        let missing = dir.path().join("none.toml");
        let ask = ThroughputArgs {
            budgets: missing.clone(),
            ..args(&["modifiers"], false)
        };
        // Nothing is built or run: the runner is never called.
        let error = run(&ask, dir.path(), &|_| panic!("counted"))
            .expect_err("no budgets")
            .to_string();
        assert_eq!(
            error,
            format!(
                "no budgets at {}: record them with `cargo xtask throughput --record`",
                missing.display()
            )
        );
        assert_eq!(main(&ask), ExitCode::from(2));
    }
}
