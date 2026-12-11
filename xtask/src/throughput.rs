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
//! highest. A count that falls further fails the check as well, and asks for the
//! budgets to be recorded again (`--record`) in the same pull request, so that
//! the gain is kept. The budgets file names the
//! environment it was recorded in (valgrind, glibc, the architecture), and a
//! check elsewhere warns.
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
//! gave one count), so it is held within [`ALLOCATION_SLACK`] calls, with no
//! percentage.

use anyhow::{Context, Result, bail};
use clap::builder::TypedValueParser as _;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// How far a count may rise above its budget before the check fails, and fall
/// below it before the check fails too, where the budgets were recorded
/// (`ubuntu-24.04`, the environment the file names). There two runs differ by
/// under 0.1%, so a bigger step is a change of the code: a rise is a
/// regression to recover or to record on purpose, a fall a gain to record. Both
/// are asked for in the pull request that made them: a gain that merged
/// unrecorded is a stale budget, and a rise inside a wider band would add up
/// with the next (#2505 re-recorded 41 counts that had crept up by 3.0%).
/// `scripts/ci/throughput_drift.py` reads the same number as its threshold, as
/// a backstop for what two pull requests do together; a test holds them equal.
pub const DRIFT_TOLERANCE: f64 = 0.01;

/// The wider band of a check on an environment other than the one the budgets
/// were recorded in (a local run): a glibc or valgrind of another version
/// moves every count by several percent, which says nothing of the code.
pub const TOLERANCE: f64 = 0.03;

/// How many allocator calls a count may differ from its budget by. The count
/// does not vary from run to run, but the earlier count of call arcs did by
/// one from machine to machine: on CI's runner Exabeam's corpus analysis made
/// one call more than here,
/// on the same build inputs, valgrind and glibc (a CPU-dependent choice in a
/// dependency; #1581). Below the smallest input set's number of analyses, so
/// one allocation more a call still fails.
pub const ALLOCATION_SLACK: u64 = 2;

/// Where the callgrind profiles of the last run are kept.
pub const PROFILES: &str = "target/throughput";

/// The file in [`PROFILES`] that `--check` leaves behind: every count beside
/// the budget it was held to (`counts_json`). CI keeps it from each push to
/// the base branch, and `scripts/ci/throughput_drift.py` reads the last few
/// (ADR 0014, "Drift").
pub const COUNTS_FILE: &str = "counts.json";

/// How the counts file is laid out; the drift script refuses another.
pub const COUNTS_SCHEMA: u64 = 1;

/// How many times each pass is counted (the default of `--runs`).
pub const RUNS: usize = 3;

const MODES: [&str; 2] = ["parse", "analyze"];
const SETS: [&str; 2] = ["corpus", "external"];

/// `cargo xtask throughput` arguments.
#[derive(Debug, clap::Args)]
pub struct ThroughputArgs {
    /// Hold the counts to the budgets: exit 1 when an instruction count is
    /// more than 1% over or under its budget (3% where the budgets were not
    /// recorded), or an allocator-call count is more than its slack off.
    #[arg(long, conflicts_with = "record")]
    pub check: bool,
    /// Write the counts as the new budgets.
    #[arg(long)]
    pub record: bool,
    /// The budgets file.
    #[arg(long, default_value = "tests/bench/instructions.toml")]
    pub budgets: PathBuf,
    /// Only these languages (names as the bench binary lists them).
    #[arg(long = "language")]
    pub languages: Vec<String>,
    /// How many times each pass is counted: the check takes the lowest, a
    /// record the highest.
    #[arg(long, default_value_t = RUNS, value_parser = clap::value_parser!(u8).range(1..).map(usize::from))]
    pub runs: usize,
}

/// One counted pass.
#[derive(Debug, Clone)]
struct Count {
    language: String,
    key: String,
    instructions: u64,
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
            }
            Some(kept) => {
                kept.instructions = kept.instructions.min(run.instructions);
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

/// Holds the counts to the budgets: false when one is over or under, has none,
/// or a budget is stale (and `--check` is given).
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
    write_counts(counts, &budgets, environment);
    if let Some(summary) = std::env::var_os("GITHUB_STEP_SUMMARY") {
        // The step summary is a convenience: the table is on stdout too.
        let _ = std::fs::OpenOptions::new()
            .append(true)
            .open(summary)
            .and_then(|mut f| std::io::Write::write_all(&mut f, report.as_bytes()));
    }
    if !ok {
        eprintln!(
            "throughput: an instruction count is more than {:.0}% off its budget (over it, or \
             under it), an allocator-call count is more than {ALLOCATION_SLACK} off, a count has \
             no budget, or a budget is stale. A rise is a regression: recover it. A fall is a \
             gain, and a rise made on purpose is a cost: in this pull request, record the budgets \
             again with `cargo xtask throughput --record` (on the image the budgets are recorded \
             on, `ubuntu-24.04`: docs/engine/THROUGHPUT.md, \"Record the budgets\") and give the \
             reason in the pull request (ADR 0014)",
            tolerance * 100.0
        );
    }
    Ok(ok)
}

/// Every count beside its budget, as the drift check reads it. Each file
/// carries the budget its run was held to, so a record between two runs starts
/// the drift over instead of reading as a fall.
fn counts_json(counts: &[Count], budgets: &Budgets, environment: &str, sha: &str) -> String {
    let rows: Vec<serde_json::Value> = counts
        .iter()
        .filter_map(|c| {
            let budget = budgets.get(&c.language)?.get(&c.key)?;
            Some(serde_json::json!({
                "language": c.language,
                "key": c.key,
                "count": c.instructions,
                "budget": budget,
            }))
        })
        .collect();
    let document = serde_json::json!({
        "schema": COUNTS_SCHEMA,
        "environment": environment,
        "sha": sha,
        "rows": rows,
    });
    // A `serde_json::Value` always serialises.
    serde_json::to_string_pretty(&document).unwrap_or_default() + "\n"
}

/// Leaves the counts in [`PROFILES`]. A convenience, like the step summary: a
/// check does not fail because the file could not be written.
fn write_counts(counts: &[Count], budgets: &Budgets, environment: &str) {
    let sha = std::env::var("GITHUB_SHA").unwrap_or_default();
    let path = Path::new(PROFILES).join(COUNTS_FILE);
    if let Err(error) = std::fs::write(&path, counts_json(counts, budgets, environment, &sha)) {
        eprintln!("throughput: not writing {}: {error}", path.display());
    }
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
    /// Whether `--check` fails on it: a fall as much as a rise, since a gain
    /// left unrecorded is a stale budget the drift check finds days later.
    fn fails(self) -> bool {
        !matches!(self, Self::Within)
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
/// an allocator-call count within [`ALLOCATION_SLACK`] calls.
fn judge(key: &str, count: u64, budget: u64, tolerance: f64) -> Verdict {
    if key.ends_with("_allocations") {
        if count > budget + ALLOCATION_SLACK {
            Verdict::Over
        } else if count + ALLOCATION_SLACK < budget {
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
            bytes: 0,
        },
        Count {
            language: name.to_owned(),
            key: format!("{case}_allocations"),
            instructions: allocations,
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
            bytes,
        },
        Count {
            language: language.to_owned(),
            key: format!("{mode}_{set}_allocations"),
            instructions: allocations,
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
         # counted pass (glibc and the loader left out), held within 3%;\n\
         # `<pass>_allocations` its entries into the allocator in the counted\n\
         # pass, held within a few calls. Two tables are not languages:\n\
         # `[datasets]`, each embedded dataset's first use, and `[modifiers]`, a\n\
         # deploy plan's modifiers (#3401). Written by\n\
         # `cargo xtask throughput --record`, the highest of several runs. Record\n\
         # again when a change lowers counts on purpose, or raises them on purpose\n\
         # with the reason in its PR.\n",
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
        // Allocator calls: within ALLOCATION_SLACK calls, whatever the size.
        let allocations = "parse_corpus_allocations";
        let t = TOLERANCE;
        assert_eq!(judge(allocations, 1_002, 1_000, t), Verdict::Within);
        assert_eq!(judge(allocations, 1_003, 1_000, t), Verdict::Over);
        assert_eq!(judge(allocations, 998, 1_000, t), Verdict::Within);
        assert_eq!(judge(allocations, 997, 1_000, t), Verdict::Under);
        assert_eq!(judge(allocations, 1_000_003, 1_000_000, t), Verdict::Over);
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
        // A gain of 50% (datadog's, exabeam's on 2026-12-08) fails the check.
        assert!(judge("parse_corpus", 500, 1_000, pinned).fails());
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
            budgets: file,
            languages: vec!["kql".into()],
            runs: 1,
        };
        let counts = [Count {
            language: "kql".into(),
            key: "parse_corpus".into(),
            instructions,
            bytes: 1,
        }];
        super::check(&args, &counts, env).expect("check")
    }

    #[test]
    fn check_fails_a_rise_and_a_fall_only_when_asked_to() {
        assert!(checked(1_000, true));
        assert!(checked(1_009, true));
        assert!(checked(991, true));
        // Over and under by more than 1%: the gate fails, as a gain recorded
        // late is what the nightly's drift check reported four nights running.
        assert!(!checked(1_011, true));
        assert!(!checked(900, true));
        assert!(!checked(500, true));
        // Without --check the table is only printed.
        assert!(checked(1_011, false));
        assert!(checked(500, false));
    }

    #[test]
    fn the_counts_the_nightly_flagged_on_2026_12_08_fail_the_pull_request_gate() {
        // The drift check's table of job 147124278217 (change from budget, in
        // percent, over a budget of 1_000_000): every one stayed in the gate
        // when it merged, as a warning or inside 3%. Each fails it now.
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
            assert!(
                judge("parse_corpus", count, 1_000_000, pinned).fails(),
                "{pass} {change}%"
            );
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
    fn the_counts_file_holds_each_count_beside_its_budget() {
        let count = |language: &str, key: &str, instructions: u64| Count {
            language: language.into(),
            key: key.into(),
            instructions,
            bytes: 1,
        };
        let counts = [
            count("esql", "parse_corpus", 1_026),
            count("esql", "parse_corpus_allocations", 40),
            count("kql", "parse_corpus", 5),
        ];
        let mut budgets = Budgets::new();
        budgets.entry("esql".into()).or_default().extend([
            ("parse_corpus".into(), 1_000),
            ("parse_corpus_allocations".into(), 41),
        ]);
        let text = counts_json(&counts, &budgets, "valgrind-3.22.0", "abc123");
        assert!(text.ends_with("}\n"));
        let document: serde_json::Value = serde_json::from_str(&text).expect("json");
        assert_eq!(document["schema"], COUNTS_SCHEMA);
        assert_eq!(document["environment"], "valgrind-3.22.0");
        assert_eq!(document["sha"], "abc123");
        // kql has no budget: nothing to drift from, so no row.
        assert_eq!(
            document["rows"],
            serde_json::json!([
                {"language": "esql", "key": "parse_corpus", "count": 1_026, "budget": 1_000},
                {"language": "esql", "key": "parse_corpus_allocations", "count": 40, "budget": 41},
            ])
        );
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
        // Recorded from two runs, the highest (110): one run's 100 is 9% under.
        assert!(run(&ask(true, 2), &profiles, &|c| fake.run(c)).expect("record"));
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
