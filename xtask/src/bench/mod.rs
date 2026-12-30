//! `cargo xtask bench`: the plan section 11 benchmarks (UC-0.8, #806).
//!
//! ```text
//! cargo xtask bench [--scale 1|10] [--json] [--out FILE] [--runs N]
//!                   [--warmup N] [--only ID,...] [--workspace DIR]
//!                   [--opentide PATH] [--lsp PATH] [--launcher PATH]
//! cargo xtask bench --check BUDGETS BENCH.json [--previous LAST.json] [--summary FILE]
//!                   [--over FILE]
//! cargo xtask bench --growth SMALL.json LARGE.json
//! cargo xtask bench --beside BUDGETS BASE.json BENCH.json
//! ```
//!
//! The run builds the heavy workspace (seed 20261107), runs every command of
//! [`SCENARIOS`] as fresh processes (a warm-up, then `--runs` measured runs,
//! each in a fresh copy of the workspace) and reports each one's median wall
//! time and median peak RSS (`wait4(2)`) as JSON ([`report::Report`]).
//! `--check` holds such a report to `tests/bench/budgets.toml` and the last
//! results of the base branch ([`check`]): the median of the last three on
//! its CPU model gates; with fewer, the last one alone is shown and advisory.
//! `--growth` compares a scale 1 and a scale 10 report of one run ([`growth`]):
//! a command that grows faster than its workspace fails, on any machine.
//!
//! The modules split computing from running: [`report`], [`check`] and [`growth`] are
//! pure and tested without a process; [`measure`], [`lsp`], [`oracle`] and
//! [`workspace`] spawn processes and touch files.

pub mod beside;
pub mod check;
pub mod growth;
pub mod lsp;
pub mod measure;
pub mod oracle;
pub mod report;
pub mod workspace;

use anyhow::{Context, Result, bail};
use report::{CommandResult, Host, Report, SCHEMA_VERSION, Sample};
use serde_json::Value;
use std::ffi::OsString;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

/// The hidden mode in which a child xtask generates the heavy workspace.
const INTERNAL_GENERATE: &str = "--internal-generate";

/// The arguments of `cargo xtask bench`.
///
/// Runs the plan section 11 benchmarks on the heavy workspace (seed 20261107):
/// each command as fresh processes, one warm-up and then --runs (5) measured
/// runs, each in a fresh copy of the workspace; reports the median wall time
/// and the median peak RSS (wait4) per command. --json prints the report as
/// JSON on stdout (progress goes to stderr); --out writes it to FILE as well.
///
/// --check holds BENCH.json to BUDGETS (tests/bench/budgets.toml) and, with
/// --previous, to the last results of the base branch (one report or a JSON
/// array of them): the median of the last three comparable ones. A median or
/// peak RSS more than 10% over it fails; with fewer than three, the last one
/// alone is compared with as advice (reported, never failed), since one sample
/// cannot tell a runner from a regression. It prints a Markdown table per command
/// (median, RSS, budget, deltas), and appends it to FILE with --summary.
///
/// --growth compares two reports of one binary on one machine, at --scale 1 and
/// at --scale 10: a command of LARGE.json that takes much more time than the
/// workspaces' ratio (12 to 15 times the time for 10 times the objects, and 40
/// for `generate docs`) fails. It needs no budget, and prints a Markdown table.
///
/// --beside compares two commits measured on one machine: a command of
/// BENCH.json whose median is more than the budgets' tolerance (10%) and noise
/// floor over BASE.json's fails. Times alone; both reports hold the same
/// commands. It prints a Markdown table.
#[derive(clap::Args, Debug)]
#[command(
    after_help = "Exit status: 0 done or passed, 1 a budget or regression check \
    failed, 2 usage error or the benchmark could not run."
)]
pub struct BenchArgs {
    /// Hold BENCH.json to BUDGETS instead of running the benchmarks
    #[arg(long, num_args = 2, value_names = ["BUDGETS", "BENCH.json"])]
    check: Option<Vec<PathBuf>>,
    /// Compare a run at --scale 1 and one at --scale 10 instead of running the benchmarks
    #[arg(
        long,
        num_args = 2,
        value_names = ["SMALL.json", "LARGE.json"],
        conflicts_with_all = [
            "check", "engine", "scale", "json", "out", "runs", "warmup", "only", "workspace",
            "opentide", "lsp", "launcher",
        ]
    )]
    growth: Option<Vec<PathBuf>>,
    /// Compare this commit's times with a base commit's, both measured on one
    /// machine, by the tolerance of BUDGETS, instead of running the benchmarks
    #[arg(
        long,
        num_args = 3,
        value_names = ["BUDGETS", "BASE.json", "BENCH.json"],
        conflicts_with_all = [
            "check", "growth", "previous", "summary", "require_reference", "over", "engine",
            "scale", "json", "out", "runs", "warmup", "only", "workspace", "opentide", "lsp",
            "launcher",
        ]
    )]
    beside: Option<Vec<PathBuf>>,
    /// With --check: also hold the report to the base branch's last results
    /// (one report, or a JSON array of them)
    #[arg(long, value_name = "LAST.json", requires = "check")]
    previous: Option<PathBuf>,
    /// With --check: append the Markdown table to FILE
    #[arg(long, value_name = "FILE", requires = "check")]
    summary: Option<PathBuf>,
    /// With --check: fail every measured command no reference applies to (CI)
    #[arg(long, requires = "check")]
    require_reference: bool,
    /// With --check: when all that fails are times over the base branch's last
    /// results, pass and leave them to a second machine: append to FILE, as a
    /// step's outputs, `over=` the commands' ids and `base=` the commit to
    /// measure them beside (--beside)
    #[arg(long, value_name = "FILE", requires = "check")]
    over: Option<PathBuf>,
    /// The implementation to run: this workspace's, built --release: the
    /// opentide binary for every command, the language server, and `load`,
    /// with startup and explain through the console script, opentide._cli:main
    #[arg(long, value_enum, default_value = "rust", conflicts_with = "check")]
    engine: EngineArg,
    /// The heavy workspace's size
    #[arg(long, value_enum, default_value = "1", conflicts_with = "check")]
    scale: Scale,
    /// Print the report as JSON on stdout (progress goes to stderr)
    #[arg(long, conflicts_with = "check")]
    json: bool,
    /// Write the report to FILE as well
    #[arg(long, value_name = "FILE", value_parser = absolute, conflicts_with = "check")]
    out: Option<PathBuf>,
    /// Measured runs per command
    #[arg(
        long,
        value_name = "N",
        default_value_t = 5,
        value_parser = clap::value_parser!(u32).range(1..),
        conflicts_with = "check"
    )]
    runs: u32,
    /// Unmeasured runs per command before them
    #[arg(long, value_name = "N", default_value_t = 1, conflicts_with = "check")]
    warmup: u32,
    /// Run only these commands (ids as in the report)
    #[arg(
        long,
        value_name = "ID",
        value_delimiter = ',',
        value_parser = clap::builder::PossibleValuesParser::new(SCENARIOS.iter().map(|s| s.id)),
        conflicts_with = "check"
    )]
    only: Option<Vec<String>>,
    /// Benchmark this workspace instead of generating one
    #[arg(long, value_name = "DIR", value_parser = absolute, conflicts_with = "check")]
    workspace: Option<PathBuf>,
    /// Run this opentide instead of building this checkout's release binary
    #[arg(long, value_name = "PATH", value_parser = absolute, conflicts_with = "check")]
    opentide: Option<PathBuf>,
    /// Run this language server instead of building this checkout's
    #[arg(long, value_name = "PATH", value_parser = absolute, conflicts_with = "check")]
    lsp: Option<PathBuf>,
    /// Run this console script for startup and explain
    /// (default: .venv/bin/opentide, from uv sync)
    #[arg(long, value_name = "PATH", value_parser = absolute, conflicts_with = "check")]
    launcher: Option<PathBuf>,
}

/// `--engine`: one value, which bench.yml passes and the report records.
#[derive(Clone, Copy, Debug, clap::ValueEnum)]
enum EngineArg {
    /// The Rust implementations of this workspace
    Rust,
}

/// `--scale`.
#[derive(Clone, Copy, Debug, clap::ValueEnum)]
enum Scale {
    /// The heavy workspace as generated
    #[value(name = "1")]
    One,
    /// Ten times its size
    #[value(name = "10")]
    Ten,
}

impl BenchArgs {
    /// What the arguments ask for.
    fn mode(self) -> Mode {
        if let Some(files) = self.check
            && let [budgets, report] = files.as_slice()
        {
            return Mode::Check(CheckOptions {
                budgets: budgets.clone(),
                report: report.clone(),
                previous: self.previous,
                summary: self.summary,
                require_reference: self.require_reference,
                over: self.over,
            });
        }
        if let Some(files) = self.growth
            && let [small, large] = files.as_slice()
        {
            return Mode::Growth(small.clone(), large.clone());
        }
        if let Some(files) = self.beside
            && let [budgets, base, head] = files.as_slice()
        {
            return Mode::Beside(budgets.clone(), base.clone(), head.clone());
        }
        Mode::Run(Options {
            engine: match self.engine {
                EngineArg::Rust => ENGINE,
            },
            scale: match self.scale {
                Scale::One => 1,
                Scale::Ten => 10,
            },
            json: self.json,
            out: self.out,
            runs: self.runs,
            warmup: self.warmup,
            only: self.only,
            workspace: self.workspace,
            opentide: self.opentide,
            lsp: self.lsp,
            launcher: self.launcher,
        })
    }
}

/// The implementation a run measures, as its report and the budgets name it.
const ENGINE: &str = "rust";

/// Which workspace a command runs in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// The heavy workspace as generated.
    Clean,
    /// The heavy workspace with every platform disabled.
    Warnings,
    /// The heavy workspace at scale 10 (5,000 rules), generated for
    /// the command whatever `--scale` says: the commands whose cost grows
    /// with the workspace beyond what 500 rules show.
    Large,
    /// An empty directory: the command reads no workspace.
    Empty,
}

/// The scale of [`Input::Large`]: ten times the heavy workspace, 5,000 rules.
const LARGE_SCALE: u32 = 10;

/// How a command is driven.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `opentide --json <args>`: one process, timed from spawn to exit.
    Cli,
    /// The language server, timed from spawn to the first diagnostics.
    Lsp,
    /// The language server as an editor keeps it busy: the longest a
    /// completion waits while the workspace's diagnostics are pulled
    /// ([`lsp::editor_latency`]).
    LspEditor,
    /// [`Kind::LspEditor`] with a keystroke before each pull: the server
    /// validates the workspace again, and the completion waits for that.
    LspEditorTyping,
    /// [`Kind::LspEditorTyping`] with the keystroke sent as a range edit, as
    /// an editor sends it under incremental sync (#2634).
    LspEditorRangeTyping,
    /// The semantic tokens of a document just opened, asked while the
    /// workspace's first diagnostics pull runs ([`lsp::tokens_during_pull`]):
    /// how long the editor's colours wait for the pull (#1767).
    LspTokensDuringPull,
    /// `opentide --version`: one process, timed from spawn to exit, that
    /// prints `opentide <version>` and nothing else (UC-3.8b, #960).
    Version,
    /// Loading and indexing the workspace, as the SDK does: one process,
    /// spawn to exit, printing what the index holds as JSON:
    /// opentide-workspace's `load` example (UC-2.1, #816).
    Load,
}

/// One benchmarked command.
#[derive(Clone, Copy, Debug)]
pub struct Scenario {
    /// The id budgets and earlier results are matched on.
    pub id: &'static str,
    /// The arguments after `opentide --json`; `{rule}` is the rule file.
    pub args: &'static [&'static str],
    /// The workspace it runs in.
    pub input: Input,
    /// How it is driven.
    pub kind: Kind,
    /// The exit codes a correct run ends with.
    pub exit_codes: &'static [i32],
    /// What its JSON must hold for the run to count; `None` when it holds
    /// what it should.
    pub expect: fn(&Value, &workspace::Workspaces) -> Option<String>,
}

fn json_ok(json: &Value, _: &workspace::Workspaces) -> Option<String> {
    (json["ok"] != Value::Bool(true)).then(|| format!("ok is {}, not true", json["ok"]))
}

fn validate_clean(json: &Value, ws: &workspace::Workspaces) -> Option<String> {
    if json.pointer("/report/ok") != Some(&Value::Bool(true)) {
        return Some("report.ok is not true: the heavy workspace must validate clean".into());
    }
    let checked = json
        .pointer("/report/stats/objects_checked")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let rules = u64::try_from(ws.rules).unwrap_or(u64::MAX);
    (checked < rules)
        .then(|| format!("report.stats.objects_checked is {checked}, fewer than the {rules} rules"))
}

fn validate_warnings(json: &Value, ws: &workspace::Workspaces) -> Option<String> {
    let warnings = json
        .pointer("/report/warnings")
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    match ws.expected_warnings {
        Some(expected) => (warnings != expected).then(|| {
            format!("{warnings} warnings, not the {expected} the generated platform blocks give")
        }),
        None => (warnings < ws.rules)
            .then(|| format!("{warnings} warnings, fewer than the {} rules", ws.rules)),
    }
}

fn deploy_dry_run(json: &Value, ws: &workspace::Workspaces) -> Option<String> {
    if json["dry_run"] != Value::Bool(true) {
        return Some("dry_run is not true".into());
    }
    json_ok(json, ws)
}

fn explain(json: &Value, _: &workspace::Workspaces) -> Option<String> {
    (json["code"] != "vocab_unknown").then(|| format!("code is {}", json["code"]))
}

fn lsp(_: &Value, _: &workspace::Workspaces) -> Option<String> {
    None
}

/// What [`Kind::Version`] prints is checked by [`verify_version`]; there is
/// no JSON to hold.
fn version_only(_: &Value, _: &workspace::Workspaces) -> Option<String> {
    None
}

fn load(json: &Value, ws: &workspace::Workspaces) -> Option<String> {
    if json["ok"] != Value::Bool(true) {
        return Some(format!("ok is {}, not true", json["ok"]));
    }
    if json["load_errors"].as_u64() != Some(0) {
        return Some(format!(
            "{} load errors in the heavy workspace",
            json["load_errors"]
        ));
    }
    let objects = json["objects"].as_u64().unwrap_or(0);
    let rules = u64::try_from(ws.rules).unwrap_or(u64::MAX);
    (objects < rules).then(|| format!("{objects} objects indexed, fewer than the {rules} rules"))
}

/// The commands of issue #806, in the order they run.
pub const SCENARIOS: &[Scenario] = &[
    Scenario {
        id: "validate_clean",
        args: &["validate"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: validate_clean,
    },
    Scenario {
        id: "validate_warnings",
        args: &["validate"],
        input: Input::Warnings,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: validate_warnings,
    },
    Scenario {
        id: "validate_file",
        args: &["validate", "--file", "{rule}"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: json_ok,
    },
    Scenario {
        id: "lint",
        args: &["lint"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: json_ok,
    },
    Scenario {
        id: "lint_file",
        args: &["lint", "--file", "{rule}"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: json_ok,
    },
    Scenario {
        id: "info",
        args: &["info"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: json_ok,
    },
    Scenario {
        id: "info_catalog",
        args: &["info", "catalog"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: json_ok,
    },
    Scenario {
        id: "deploy_dry_run",
        args: &["deploy", "--dry-run", "--all", "--strategy", "PREVIEW"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: deploy_dry_run,
    },
    Scenario {
        id: "generate_docs",
        args: &["generate", "docs"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: json_ok,
    },
    Scenario {
        id: "generate_exports_navigator",
        args: &["generate", "exports", "navigator"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: json_ok,
    },
    Scenario {
        id: "rules_unreviewed",
        args: &["rules", "unreviewed"],
        input: Input::Clean,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: json_ok,
    },
    Scenario {
        id: "explain",
        args: &["explain", "vocab_unknown"],
        input: Input::Empty,
        kind: Kind::Cli,
        exit_codes: &[0],
        expect: explain,
    },
    Scenario {
        id: "startup",
        args: &["--version"],
        input: Input::Empty,
        kind: Kind::Version,
        exit_codes: &[0],
        expect: version_only,
    },
    Scenario {
        id: "load",
        args: &[],
        input: Input::Clean,
        kind: Kind::Load,
        exit_codes: &[0],
        expect: load,
    },
    Scenario {
        id: "lsp_first_diagnostics",
        args: &["lsp", "start"],
        input: Input::Clean,
        kind: Kind::Lsp,
        exit_codes: &[0],
        expect: lsp,
    },
    Scenario {
        id: "lsp_editor_latency",
        args: &["lsp", "start"],
        input: Input::Clean,
        kind: Kind::LspEditor,
        exit_codes: &[0],
        expect: lsp,
    },
    Scenario {
        id: "lsp_editor_typing_latency",
        args: &["lsp", "start"],
        input: Input::Clean,
        kind: Kind::LspEditorTyping,
        exit_codes: &[0],
        expect: lsp,
    },
    Scenario {
        id: "lsp_editor_range_typing_latency",
        args: &["lsp", "start"],
        input: Input::Clean,
        kind: Kind::LspEditorRangeTyping,
        exit_codes: &[0],
        expect: lsp,
    },
    Scenario {
        id: "lsp_editor_typing_latency_5000",
        args: &["lsp", "start"],
        input: Input::Large,
        kind: Kind::LspEditorTyping,
        exit_codes: &[0],
        expect: lsp,
    },
    Scenario {
        id: "lsp_tokens_during_first_pull",
        args: &["lsp", "start"],
        input: Input::Clean,
        kind: Kind::LspTokensDuringPull,
        exit_codes: &[0],
        expect: lsp,
    },
];

/// The options of a run.
#[derive(Clone, Debug)]
pub struct Options {
    /// The engine, as the report names it.
    pub engine: &'static str,
    /// The heavy workspace's scale.
    pub scale: u32,
    /// Print the report as JSON on stdout.
    pub json: bool,
    /// Write the report to this file as well.
    pub out: Option<PathBuf>,
    /// Measured runs per command.
    pub runs: u32,
    /// Unmeasured runs per command before them.
    pub warmup: u32,
    /// Only these command ids.
    pub only: Option<Vec<String>>,
    /// A workspace to benchmark instead of the generated one.
    pub workspace: Option<PathBuf>,
    /// An opentide to run instead of this checkout's release binary.
    pub opentide: Option<PathBuf>,
    /// A language server to run instead of this checkout's.
    pub lsp: Option<PathBuf>,
    /// The console script to run for the `startup` and `explain` scenarios
    /// (`LAUNCHER`).
    pub launcher: Option<PathBuf>,
}

/// The arguments of `--check`.
#[derive(Clone, Debug)]
pub struct CheckOptions {
    /// The budgets file.
    pub budgets: PathBuf,
    /// The report to check.
    pub report: PathBuf,
    /// The base branch's last results: one report, or a JSON array of them.
    pub previous: Option<PathBuf>,
    /// A file to append the Markdown summary to (`$GITHUB_STEP_SUMMARY`).
    pub summary: Option<PathBuf>,
    /// Fail every measured command no reference applies to (CI).
    pub require_reference: bool,
    /// Where the outputs for a second machine go (`$GITHUB_OUTPUT`).
    pub over: Option<PathBuf>,
}

/// What the arguments ask for.
#[derive(Clone, Debug)]
pub enum Mode {
    /// Run the benchmarks.
    Run(Options),
    /// Check a report.
    Check(CheckOptions),
    /// Compare a report of a small workspace with one of a large workspace.
    Growth(PathBuf, PathBuf),
    /// Compare a base commit's report with this commit's, by the budgets'
    /// policy: budgets, base, this commit.
    Beside(PathBuf, PathBuf, PathBuf),
}

/// A path argument made absolute against the working directory: the
/// commands run in a workspace copy, where a relative path means nothing.
fn absolute(text: &str) -> Result<PathBuf, String> {
    std::path::absolute(text).map_err(|error| format!("cannot resolve {text}: {error}"))
}

/// The hidden modes in which a child xtask works for a benchmark
/// (`--internal-generate`): `Some` with the exit code
/// when `args` (those after `bench`) name one. They are this binary calling
/// itself, not part of the command line.
pub fn internal(args: &[String]) -> Option<ExitCode> {
    if let [flag, scale, dir] = args
        && flag == INTERNAL_GENERATE
    {
        let outcome = scale
            .parse::<u32>()
            .context("scale")
            .and_then(|scale| generate_here(scale, (dir != "-").then(|| Path::new(dir))));
        return Some(match outcome {
            Ok(generated) => {
                println!("{} {}", generated.blocks, generated.digest);
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("xtask bench {INTERNAL_GENERATE}: {err:#}");
                ExitCode::from(2)
            }
        });
    }
    None
}

/// `cargo xtask bench`: runs or checks, and prints.
pub fn main(args: BenchArgs) -> ExitCode {
    match args.mode() {
        Mode::Check(options) => match run_check(&options) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::FAILURE,
            Err(err) => {
                eprintln!("xtask bench --check: {err:#}");
                ExitCode::from(2)
            }
        },
        Mode::Growth(small, large) => match run_growth(&small, &large) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::FAILURE,
            Err(err) => {
                eprintln!("xtask bench --growth: {err:#}");
                ExitCode::from(2)
            }
        },
        Mode::Beside(budgets, base, head) => match run_beside(&budgets, &base, &head) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::FAILURE,
            Err(err) => {
                eprintln!("xtask bench --beside: {err:#}");
                ExitCode::from(2)
            }
        },
        Mode::Run(options) => match run(&options) {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("xtask bench: {err:#}");
                ExitCode::from(2)
            }
        },
    }
}

/// Appends `text` to the file at `path`, as a step writes to the files that
/// GitHub gives it.
fn append(path: &Path, text: &str) -> Result<()> {
    std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .with_context(|| format!("open {}", path.display()))?
        .write_all(text.as_bytes())
        .with_context(|| format!("write {}", path.display()))
}

fn run_check(options: &CheckOptions) -> Result<bool> {
    let (mut outcome, report) = check::check_files(
        &options.budgets,
        &options.report,
        options.previous.as_deref(),
        options.require_reference,
    )?;
    let left = match &options.over {
        Some(path) => {
            let left = outcome.leave_to_a_second_machine();
            if let Some(left) = &left {
                let outputs = format!("over={}\nbase={}\n", left.commands.join(","), left.base);
                append(path, &outputs)?;
            }
            left
        }
        None => None,
    };
    let summary = check::summary_markdown(&outcome, &report);
    print!("{summary}");
    if let Some(path) = &options.summary {
        append(path, &summary)?;
    }
    for failure in &outcome.failures {
        eprintln!("error: {failure}");
    }
    if let Some(left) = left {
        eprintln!(
            "bench --check: slower than the last results, a second machine decides: {}",
            left.commands.join(", ")
        );
    } else if outcome.passed() {
        eprintln!("bench --check: every command is within its budget");
    } else {
        eprintln!(
            "bench --check: {} failure(s) against {}",
            outcome.failures.len(),
            options.budgets.display()
        );
    }
    Ok(outcome.passed())
}

fn read_report(path: &Path) -> Result<report::Report> {
    std::fs::read_to_string(path)
        .context("read it")
        .and_then(|text| check::parse_report(&text))
        .with_context(|| path.display().to_string())
}

fn run_beside(budgets: &Path, base: &Path, head: &Path) -> Result<bool> {
    let text =
        std::fs::read_to_string(budgets).with_context(|| format!("read {}", budgets.display()))?;
    let policy = check::Budgets::parse(&text)?.policy;
    let base = read_report(base)?;
    let rows = beside::beside(&base, &read_report(head)?, &policy)?;
    print!("{}", beside::table(&base, &rows));
    for row in rows.iter().filter(|row| row.slower) {
        eprintln!(
            "error: {} took {:.3} s, {:.3} s at the base commit on the same machine",
            row.id, row.head_s, row.base_s
        );
    }
    Ok(rows.iter().all(|row| !row.slower))
}

fn run_growth(small: &Path, large: &Path) -> Result<bool> {
    let growths = growth::growth(&read_report(small)?, &read_report(large)?)?;
    print!("{}", growth::table(&growths));
    let failed: Vec<&growth::Growth> = growths.iter().filter(|growth| !growth.passed()).collect();
    for growth in &failed {
        eprintln!(
            "error: {} took {:.3} s on the large workspace, over {:.3} s: it grows faster than the workspace",
            growth.id, growth.large_s, growth.limit_s
        );
    }
    Ok(failed.is_empty())
}

/// The workspace root and the target directory, from `cargo metadata`, found
/// at run time (as `check-layers` does: never a path compiled in).
fn cargo_paths() -> Result<(PathBuf, PathBuf)> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let mut command = std::process::Command::new(&cargo);
    command.args(["metadata", "--format-version", "1", "--no-deps"]);
    if let Some(dir) = std::env::var_os("CARGO_MANIFEST_DIR") {
        command.current_dir(dir);
    }
    let output = command.output().context("run cargo metadata")?;
    if !output.status.success() {
        bail!(
            "cargo metadata failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        );
    }
    let metadata: Value = serde_json::from_slice(&output.stdout).context("parse cargo metadata")?;
    let root = metadata["workspace_root"]
        .as_str()
        .context("cargo metadata names no workspace_root")?;
    let target = metadata["target_directory"]
        .as_str()
        .context("cargo metadata names no target_directory")?;
    Ok((PathBuf::from(root), PathBuf::from(target)))
}

/// The program and arguments for a scenario, or why it has none.
enum Program {
    Run(PathBuf, Vec<OsString>),
    /// The console script ([`LAUNCHER`]).
    Launcher(PathBuf, Vec<OsString>),
    Missing(String),
}

/// The scenarios the oracle's recorded report has no numbers for: `startup`
/// measures the console script of this repository, `opentide._cli:main`, not
/// the oracle's start, and the editor's steady state is the Rust server's
/// budget.
pub const ORACLE_UNMEASURED: &[&str] = &[
    "startup",
    "lsp_editor_latency",
    "lsp_editor_typing_latency",
    "lsp_editor_range_typing_latency",
    "lsp_editor_typing_latency_5000",
    "lsp_tokens_during_first_pull",
];

/// The scenarios measured through the console script,
/// `opentide._cli:main` (UC-3.8b, #960; UC-6.2, #841): the plan's startup budgets,
/// `opentide --version` in 20 ms and `explain` in 30 ms (section 11; #830),
/// are what `pip install opentide` gives a person, launcher included.
const LAUNCHER: &[&str] = &["startup", "explain"];

/// Whether a scenario is measured on the Rust CLI's `opentide`
/// binary (opentide-cli, built `--release`): every command-line scenario but
/// the [`LAUNCHER`] ones. Since UC-6.2 (#841) the Rust CLI runs every command.
fn rust_cli(scenario: &Scenario) -> bool {
    scenario.kind == Kind::Cli && !LAUNCHER.contains(&scenario.id)
}

/// What a run uses for its command-line scenarios.
#[derive(Debug, PartialEq, Eq)]
enum RustCli {
    /// `--opentide`, which the report records as its `oracle`.
    Given(PathBuf),
    /// The release binary built from this checkout.
    Build,
    /// No selected scenario runs the Rust CLI.
    Neither,
}

/// The Rust CLI a run uses for `selected`. With `--opentide` given, a selected
/// scenario that would still run this checkout's build is refused, or two
/// binaries compared from one checkout would measure that checkout's code
/// twice: the language server without `--lsp`, `startup` and `explain`
/// without `--launcher`, and `load`, which has no override.
///
/// # Errors
///
/// The scenarios `--opentide` would not cover, or none that runs it.
fn rust_cli_plan(selected: &[&Scenario], options: &Options) -> Result<RustCli, String> {
    let cli = selected.iter().any(|s| rust_cli(s));
    let Some(given) = &options.opentide else {
        return Ok(if cli {
            RustCli::Build
        } else {
            RustCli::Neither
        });
    };
    let checkouts: Vec<&str> = selected
        .iter()
        .filter(|s| {
            s.kind == Kind::Load
                || (matches!(
                    s.kind,
                    Kind::Lsp
                        | Kind::LspEditor
                        | Kind::LspEditorTyping
                        | Kind::LspEditorRangeTyping
                        | Kind::LspTokensDuringPull
                ) && options.lsp.is_none())
                || (LAUNCHER.contains(&s.id) && options.launcher.is_none())
        })
        .map(|s| s.id)
        .collect();
    if !checkouts.is_empty() {
        return Err(format!(
            "--opentide measures that binary, but {} would run this checkout's build: \
             pass --lsp and --launcher for theirs, or leave them out with --only \
             (load has no override)",
            checkouts.join(", ")
        ));
    }
    if !cli {
        return Err("--opentide is given, but no selected command runs the Rust CLI".into());
    }
    Ok(RustCli::Given(given.clone()))
}

/// The programs a run has: what it built, or was given.
#[derive(Clone, Copy, Debug, Default)]
struct Programs<'a> {
    /// The Rust CLI's binary.
    opentide: Option<&'a Path>,
    /// The language server.
    lsp: Option<&'a Path>,
    /// opentide-workspace's `load` example.
    load: Option<&'a Path>,
    /// The console script, `opentide._cli:main` ([`LAUNCHER`]).
    launcher: Option<&'a Path>,
}

/// The program a scenario runs.
fn program(
    scenario: &Scenario,
    programs: &Programs<'_>,
    ws: Option<&workspace::Workspaces>,
) -> Program {
    let Programs {
        opentide,
        lsp,
        load: load_bin,
        launcher,
    } = *programs;
    let rule = ws.map(|ws| ws.rule.clone()).unwrap_or_default();
    let args = |prefix: &[&str]| -> Vec<OsString> {
        prefix
            .iter()
            .map(OsString::from)
            .chain(scenario.args.iter().map(|arg| {
                if *arg == "{rule}" {
                    rule.clone().into_os_string()
                } else {
                    OsString::from(arg)
                }
            }))
            .collect()
    };
    match scenario.kind {
        _ if LAUNCHER.contains(&scenario.id) => match launcher {
            Some(launcher) => Program::Launcher(
                launcher.to_owned(),
                args(if scenario.kind == Kind::Version {
                    &[]
                } else {
                    &["--json"]
                }),
            ),
            None => Program::Missing(
                "no launcher: run `uv sync --group dev`, which installs .venv/bin/opentide, \
                 or pass --launcher PATH"
                    .into(),
            ),
        },
        Kind::Version => Program::Missing("startup runs through the launcher".into()),
        Kind::Lsp
        | Kind::LspEditor
        | Kind::LspEditorTyping
        | Kind::LspEditorRangeTyping
        | Kind::LspTokensDuringPull => match lsp {
            Some(lsp) => Program::Run(lsp.to_owned(), vec![OsString::from("--stdio")]),
            None => Program::Missing("no language server".into()),
        },
        Kind::Load => match load_bin {
            Some(bin) => Program::Run(bin.to_owned(), Vec::new()),
            None => Program::Missing("no load example".into()),
        },
        Kind::Cli => match opentide {
            Some(cli) => Program::Run(cli.to_owned(), args(&["--json"])),
            None => Program::Missing("no Rust CLI built".into()),
        },
    }
}

/// A command line for a reader.
fn display(program: &Path, args: &[OsString]) -> String {
    let name = program
        .file_name()
        .map_or_else(|| program.to_string_lossy(), |n| n.to_string_lossy());
    let mut text = name.into_owned();
    for arg in args {
        text.push(' ');
        text.push_str(&arg.to_string_lossy());
    }
    text
}

fn run(options: &Options) -> Result<()> {
    // Held, touched, until the run ends (test-only, measure::TEST_BALLAST_ENV).
    let ballast = measure::test_ballast()?;
    if let Some(ballast) = &ballast {
        std::hint::black_box(ballast);
        eprintln!(
            "bench: {} is set: xtask holds {} MiB (test-only)",
            measure::TEST_BALLAST_ENV,
            ballast.len() >> 20
        );
    }
    let (root, target) = cargo_paths()?;
    let base = target.join("xtask-bench");
    // One work directory per run: two runs at once never share a copy.
    std::fs::create_dir_all(&base).with_context(|| format!("create {}", base.display()))?;
    let work = tempfile::Builder::new()
        .prefix(&format!("work-{}-{}-", options.engine, options.scale))
        .tempdir_in(&base)
        .with_context(|| format!("create a work directory in {}", base.display()))?;
    let outcome = run_in(options, &root, work.path());
    drop(ballast);
    let path = work.path().to_path_buf();
    if let Err(err) = work.close() {
        eprintln!("bench: could not remove {}: {err}", path.display());
    }
    outcome
}

/// The programs a run built or was given, owned.
struct Built {
    opentide: Option<PathBuf>,
    lsp: Option<PathBuf>,
    load: Option<PathBuf>,
    launcher: Option<PathBuf>,
    /// What the report records as its `oracle`: the path given with
    /// `--opentide`, so that it is not compared with this checkout's results.
    oracle: Option<String>,
}

fn run_in(options: &Options, root: &Path, work: &Path) -> Result<()> {
    let inject = measure::injected_sleep()?;
    if let Some(sleep) = inject {
        eprintln!(
            "bench: {} is set: every measured run is {} ms slower (test-only)",
            measure::INJECT_SLEEP_ENV,
            sleep.as_millis()
        );
    }

    let selected: Vec<&Scenario> = SCENARIOS
        .iter()
        .filter(|s| {
            options
                .only
                .as_ref()
                .is_none_or(|only| only.iter().any(|id| id == s.id))
        })
        .collect();
    let needs_workspace = selected
        .iter()
        .any(|s| matches!(s.input, Input::Clean | Input::Warnings));
    let needs_large = selected.iter().any(|s| s.input == Input::Large);

    let built = build_programs(options, root, &selected, &Builders::CARGO)?;
    let (workspaces, digest) = prepare_workspaces(options, &selected, work, needs_workspace)?;
    let large = prepare_large(options, work, needs_large, workspaces.as_ref())?;

    let mut results = Vec::new();
    for scenario in selected {
        let workspaces = if scenario.input == Input::Large {
            large.as_ref()
        } else {
            workspaces.as_ref()
        };
        if scenario.input == Input::Large && workspaces.is_none() {
            let command = format!("opentide --json {}", scenario.args.join(" "));
            let why =
                "the 5,000-rule workspace is generated, and this run names a workspace of its own";
            eprintln!("bench: {}: {why}", scenario.id);
            results.push(CommandResult::not_implemented(scenario.id, &command, why));
            continue;
        }
        results.push(measure_selected(
            scenario, &built, workspaces, work, options, inject,
        )?);
    }

    let report = Report {
        schema_version: SCHEMA_VERSION,
        engine: options.engine.to_owned(),
        scale: options.scale,
        seed: options.workspace.is_none().then_some(workspace::SEED),
        workspace_digest: match (&options.workspace, digest) {
            (Some(_), _) => None,
            (None, Some(digest)) => Some(digest),
            (None, None) => Some(generate(options.scale, None)?.digest),
        },
        runs: options.runs,
        warmup: options.warmup,
        oracle: built.oracle,
        host: host(),
        git_sha: git_sha(root),
        created_unix: std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_secs()),
        results,
    };
    let json = serde_json::to_string_pretty(&report)? + "\n";
    if let Some(out) = &options.out {
        std::fs::write(out, &json).with_context(|| format!("write {}", out.display()))?;
    }
    if options.json {
        print!("{json}");
    } else {
        print!("{}", table(&report));
    }
    Ok(())
}

/// Whether a selected scenario drives the language server, so that the
/// server is built for the run.
fn needs_lsp(selected: &[&Scenario]) -> bool {
    selected.iter().any(|s| {
        matches!(
            s.kind,
            Kind::Lsp
                | Kind::LspEditor
                | Kind::LspEditorTyping
                | Kind::LspEditorRangeTyping
                | Kind::LspTokensDuringPull
        )
    })
}

/// The keystroke an editor scenario sends before each pull.
fn keystroke_for(kind: Kind) -> lsp::Keystroke {
    match kind {
        Kind::LspEditorTyping => lsp::Keystroke::Whole,
        Kind::LspEditorRangeTyping => lsp::Keystroke::Range,
        _ => lsp::Keystroke::None,
    }
}

/// What the editor note says each cycle sent before its pull.
fn keystroke_phrase(keystroke: lsp::Keystroke) -> &'static str {
    match keystroke {
        lsp::Keystroke::Range => "a keystroke sent as a range edit, the pull of its document and ",
        lsp::Keystroke::Whole => "a keystroke, the pull of its document and ",
        lsp::Keystroke::None => "",
    }
}

/// The builds of the Rust programs a run may need: `cargo build`s in a run,
/// recorders in a test.
struct Builders {
    cli: fn(&Path) -> Result<PathBuf>,
    load: fn(&Path) -> Result<PathBuf>,
    lsp: fn(&Path) -> Result<PathBuf>,
}

impl Builders {
    /// The real builds.
    const CARGO: Self = Self {
        cli: oracle::build_cli,
        load: oracle::build_load,
        lsp: oracle::build_lsp,
    };
}

/// Builds or takes from the options the programs the selected scenarios run.
fn build_programs(
    options: &Options,
    root: &Path,
    selected: &[&Scenario],
    builders: &Builders,
) -> Result<Built> {
    let (opentide, oracle) = match rust_cli_plan(selected, options).map_err(anyhow::Error::msg)? {
        RustCli::Given(path) => {
            let shown = path.display().to_string();
            (Some(path), Some(shown))
        }
        RustCli::Build => (Some((builders.cli)(root)?), None),
        RustCli::Neither => (None, None),
    };
    let load = selected
        .iter()
        .any(|s| s.kind == Kind::Load)
        .then(|| (builders.load)(root))
        .transpose()?;
    // The console script of this repository's environment (`uv sync`): its
    // `opentide._native` is the develop profile's build (release without LTO).
    let launcher = options.launcher.clone().or_else(|| {
        Some(root.join(".venv").join("bin").join("opentide")).filter(|path| path.is_file())
    });
    let lsp = match &options.lsp {
        Some(path) => Some(path.clone()),
        None => needs_lsp(selected)
            .then(|| (builders.lsp)(root))
            .transpose()?,
    };
    Ok(Built {
        opentide,
        lsp,
        load,
        launcher,
        oracle,
    })
}

/// The workspace of `Input::Clean` and `Input::Warnings` (and the generator's
/// digest, which names the workspace in the report, also when no selected
/// command reads it: then nothing is written).
fn prepare_workspaces(
    options: &Options,
    selected: &[&Scenario],
    work: &Path,
    needs_workspace: bool,
) -> Result<(Option<workspace::Workspaces>, Option<String>)> {
    let mut digest = None;
    if !needs_workspace {
        return Ok((None, digest));
    }
    let (source, expected_warnings) = match &options.workspace {
        Some(dir) => (dir.clone(), None),
        None => {
            let generated = generate(options.scale, Some(&work.join("generated")))?;
            digest = Some(generated.digest);
            (work.join("generated"), Some(generated.blocks))
        }
    };
    let with_warnings = selected.iter().any(|s| s.input == Input::Warnings);
    let mut ws = workspace::prepare(&source, work, with_warnings)?;
    // Every platform block of a rule is one `platform_not_enabled`
    // warning once its platform is disabled: exactly as many as the
    // generator wrote; a workspace of one's own must warn once per rule.
    ws.expected_warnings = expected_warnings;
    eprintln!(
        "bench: workspace {} ({} rules{})",
        source.display(),
        ws.rules,
        if with_warnings {
            format!(
                "; {} platforms disabled for validate_warnings",
                ws.disabled_platforms
            )
        } else {
            String::new()
        }
    );
    Ok((Some(ws), digest))
}

/// The large workspace of `Input::Large`: the heavy workspace as it is when
/// the run is of that scale already, else generated beside it (not for a
/// workspace of one's own, which has no scale).
fn prepare_large(
    options: &Options,
    work: &Path,
    needs_large: bool,
    workspaces: Option<&workspace::Workspaces>,
) -> Result<Option<workspace::Workspaces>> {
    Ok(match (needs_large, &options.workspace) {
        (false, _) | (_, Some(_)) => None,
        (true, None) if options.scale == LARGE_SCALE && workspaces.is_some() => workspaces.cloned(),
        (true, None) => {
            let generated = work.join("generated-large");
            generate(LARGE_SCALE, Some(&generated))?;
            let ws = workspace::prepare(&generated, &work.join("large"), false)?;
            eprintln!(
                "bench: large workspace {} ({} rules)",
                generated.display(),
                ws.rules
            );
            Some(ws)
        }
    })
}

/// Measures one scenario with the programs `built` holds.
fn measure_selected(
    scenario: &Scenario,
    built: &Built,
    workspaces: Option<&workspace::Workspaces>,
    work: &Path,
    options: &Options,
    inject: Option<Duration>,
) -> Result<CommandResult> {
    let programs = Programs {
        opentide: built.opentide.as_deref(),
        lsp: built.lsp.as_deref(),
        load: built.load.as_deref(),
        launcher: built.launcher.as_deref(),
    };
    let (program, args, launch) = match program(scenario, &programs, workspaces) {
        Program::Missing(why) => {
            let command = format!("opentide --json {}", scenario.args.join(" "));
            eprintln!("bench: {}: {why}", scenario.id);
            return Ok(CommandResult::not_implemented(scenario.id, &command, &why));
        }
        Program::Run(program, args) => (program, args, Launch::Direct),
        Program::Launcher(program, args) => (program, args, Launch::Launcher),
    };
    measure_scenario(
        scenario, &program, &args, launch, workspaces, work, options, inject,
    )
    .with_context(|| format!("{} ({})", scenario.id, display(&program, &args)))
}

/// Generates the heavy workspace into `dir` with UC-0.6's generator (`cargo
/// xtask corpus generate --seed 20261107 [--scale 10]`, the same code), or
/// with `None` only computes it, and returns the number of platform blocks
/// its rules hold and its digest.
///
/// The generator runs in a child xtask (`bench --internal-generate`): the
/// corpus it builds in memory (about 110 MiB at scale 10) would otherwise
/// stay in this process, whose high-water mark is the floor under a child's
/// `ru_maxrss` (`measure::own_peak_rss`).
fn generate(scale: u32, dir: Option<&Path>) -> Result<Generated> {
    let exe = std::env::current_exe().context("find this xtask")?;
    let output = std::process::Command::new(&exe)
        .arg("bench")
        .arg(INTERNAL_GENERATE)
        .arg(scale.to_string())
        .arg(dir.map_or_else(|| OsString::from("-"), |d| d.as_os_str().to_owned()))
        .stderr(std::process::Stdio::inherit())
        .output()
        .with_context(|| format!("run {} bench {INTERNAL_GENERATE}", exe.display()))?;
    if !output.status.success() {
        bail!("generating the heavy workspace failed ({})", output.status);
    }
    let text = String::from_utf8_lossy(&output.stdout);
    Generated::parse(&text)
        .with_context(|| format!("the generator printed {text:?}, not `<blocks> <digest>`"))
}

/// What the generator child reports: the platform blocks of its rules and
/// the workspace's digest.
#[derive(Debug, PartialEq, Eq)]
struct Generated {
    blocks: usize,
    digest: String,
}

impl Generated {
    fn parse(text: &str) -> Option<Self> {
        let (blocks, digest) = text.trim().split_once(' ')?;
        Some(Self {
            blocks: blocks.parse().ok()?,
            digest: digest.to_owned(),
        })
    }
}

/// `bench --internal-generate SCALE DIR|-`: writes the heavy workspace to
/// DIR (nothing for `-`) and prints the number of platform blocks its rules
/// hold and its digest.
fn generate_here(scale: u32, dir: Option<&Path>) -> Result<Generated> {
    let counts = crate::corpus::generate::Counts::scaled(f64::from(scale))
        .with_context(|| format!("scale {scale}"))?;
    let options = crate::corpus::generate::Options {
        counts,
        platforms: oracle::ORACLE_PLATFORMS,
        ..crate::corpus::generate::Options::new(workspace::SEED)
    };
    let generated = crate::corpus::generate::generate(&options);
    if let Some(dir) = dir {
        if dir.exists() {
            std::fs::remove_dir_all(dir).with_context(|| format!("remove {}", dir.display()))?;
        }
        crate::corpus::cli::write_workspace(&generated, dir)?;
    }
    let blocks = generated
        .family(crate::corpus::workspace::Family::Rule)
        .map(|rule| rule.platforms.len())
        .sum();
    eprintln!(
        "bench: generated the heavy workspace, seed {} ({}, {blocks} platform blocks); digest {}",
        workspace::SEED,
        generated.summary(),
        generated.digest()
    );
    Ok(Generated {
        blocks,
        digest: generated.digest(),
    })
}

/// How a measured program is started.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Launch {
    /// As it is.
    Direct,
    /// The console script. Its warm-up runs may
    /// write the bytecode of the package's modules, as a wheel's install
    /// compiles them: a measured run that compiled them would measure the
    /// compiler.
    Launcher,
}

#[expect(
    clippy::too_many_arguments,
    reason = "one scenario's whole setting, passed once per scenario"
)]
fn measure_scenario(
    scenario: &Scenario,
    program: &Path,
    args: &[OsString],
    launch: Launch,
    workspaces: Option<&workspace::Workspaces>,
    work: &Path,
    options: &Options,
    inject: Option<Duration>,
) -> Result<CommandResult> {
    let source = match scenario.input {
        Input::Clean => Some(workspaces.context("no workspace")?.clean.as_path()),
        Input::Warnings => Some(workspaces.context("no workspace")?.warnings.as_path()),
        Input::Large => Some(workspaces.context("no workspace")?.clean.as_path()),
        Input::Empty => None,
    };
    let run_root = work.join("run");
    let mut samples: Vec<Sample> = Vec::new();
    let mut note = None;
    for index in 0..options.warmup + options.runs {
        let measured_run = index >= options.warmup;
        let run_dir = measure::RunDir::prepare(&run_root, source)?;
        let sleep = if measured_run { inject } else { None };
        let sample = match scenario.kind {
            Kind::Cli | Kind::Load | Kind::Version => {
                let mut command = measure::command(program, args, &run_dir)?;
                if launch == Launch::Launcher && !measured_run {
                    command.env_remove("PYTHONDONTWRITEBYTECODE");
                }
                let measured = measure::run_isolated(&command, &run_dir, sleep)?;
                if scenario.kind == Kind::Version {
                    verify_version(&run_dir, measured.exit_code)?;
                } else {
                    verify_cli(scenario, &run_dir, measured.exit_code, workspaces)?;
                }
                let distinct = measure::distinct_from_own(
                    measured.sample.peak_rss_bytes,
                    measured.own_peak_rss,
                );
                match distinct {
                    // `--version` is a smaller process than xtask: its peak is
                    // under the floor, and only its time has a budget.
                    Err(_) if scenario.kind == Kind::Version => {
                        note = Some(
                            "peak RSS at or under xtask's own, the floor of a child's: \
                             only the time is held to a budget"
                                .to_owned(),
                        );
                    }
                    distinct => distinct?,
                }
                measured.sample
            }
            Kind::LspEditor
            | Kind::LspEditorTyping
            | Kind::LspEditorRangeTyping
            | Kind::LspTokensDuringPull => {
                let ws = workspaces.context("no workspace")?;
                let (sample, text) = editor_sample(scenario.kind, program, args, &run_dir, ws)?;
                note = Some(text);
                sample
            }
            Kind::Lsp => {
                let ws = workspaces.context("no workspace")?;
                let first = lsp::first_diagnostics(program, args, &run_dir, &ws.rule, sleep)?;
                note = Some(format!(
                    "{}: spawn to the first textDocument/publishDiagnostics for {} \
                     ({} diagnostics) in a workspace of {} rules",
                    display(program, args),
                    ws.rule.display(),
                    first.diagnostics,
                    ws.rules
                ));
                first.sample
            }
        };
        if measured_run {
            samples.push(sample);
        }
    }
    if inject.is_some() {
        note = Some(format!(
            "{}{}was set: the numbers include an injected sleep",
            note.map(|n| n + "; ").unwrap_or_default(),
            measure::INJECT_SLEEP_ENV.to_owned() + " "
        ));
    }
    let command = display(program, args);
    let result = CommandResult::measured(scenario.id, &command, &samples, note);
    #[expect(
        clippy::cast_precision_loss,
        reason = "an RSS in bytes is far below 2^52"
    )]
    let rss_mib = result.peak_rss_bytes.unwrap_or_default() as f64 / (1024.0 * 1024.0);
    eprintln!(
        "bench: {}: median {:.3} s, peak RSS {rss_mib:.1} MiB ({} runs)",
        scenario.id,
        result.median_s.unwrap_or_default(),
        samples.len()
    );
    if run_root.exists() {
        std::fs::remove_dir_all(&run_root)
            .with_context(|| format!("remove {}", run_root.display()))?;
    }
    Ok(result)
}

/// Whether `kind` is the tokens-during-pull scenario, the editor run whose sample is the
/// semantic tokens' wait, not a completion's.
fn measures_tokens_during_pull(kind: Kind) -> bool {
    kind == Kind::LspTokensDuringPull
}

/// One run of [`Kind::LspEditor`], [`Kind::LspEditorTyping`] or
/// [`Kind::LspTokensDuringPull`]: its sample and the note that says what was
/// measured.
fn editor_sample(
    kind: Kind,
    program: &Path,
    args: &[OsString],
    run_dir: &measure::RunDir,
    ws: &workspace::Workspaces,
) -> Result<(Sample, String)> {
    if measures_tokens_during_pull(kind) {
        let measured = lsp::tokens_during_pull(program, args, run_dir, &ws.rule)?;
        let note = format!(
            "{}: how long textDocument/semanticTokens/full of the opened rule waited, \
             sent {} ms after the first workspace/diagnostic pull of the workspace's {} \
             rules began (that pull took {:.3} s)",
            display(program, args),
            lsp::TOKENS_AFTER_PULL.as_millis(),
            ws.rules,
            measured.pull.as_secs_f64()
        );
        return Ok((measured.sample, note));
    }
    let keystroke = keystroke_for(kind);
    let latency = lsp::editor_latency(program, args, run_dir, &ws.rule, keystroke)?;
    let note = format!(
        "{}: the longest a textDocument/completion waited, of {} each sent {} \
         after {}a workspace/diagnostic pull of the workspace's {} rules (the \
         first pull took {:.3} s, the median of the others {:.3} s)",
        display(program, args),
        lsp::EDITOR_CYCLES,
        if keystroke == lsp::Keystroke::None {
            "2 ms"
        } else {
            "2 to 20 ms"
        },
        keystroke_phrase(keystroke),
        ws.rules,
        latency.first_pull.as_secs_f64(),
        latency.repeat_pull.as_secs_f64()
    );
    Ok((latency.sample, note))
}

/// A `--version` run counts only when it exits 0 and prints one line,
/// `opentide <version>`, and nothing on stderr.
fn verify_version(run_dir: &measure::RunDir, exit_code: Option<i32>) -> Result<()> {
    let stdout = run_dir.read_stdout()?;
    let stderr = run_dir.stderr_tail();
    if exit_code != Some(0) {
        bail!("exited {exit_code:?}, not 0 (stdout: {stdout}; stderr: {stderr})");
    }
    let line = stdout.strip_suffix('\n').unwrap_or(&stdout);
    let version = line.strip_prefix("opentide ").unwrap_or_default();
    if version.is_empty() || version.contains(char::is_whitespace) {
        bail!("printed {stdout:?}, not `opentide <version>`");
    }
    if !stderr.trim().is_empty() {
        bail!("wrote to stderr: {stderr}");
    }
    Ok(())
}

/// A run counts only when it ended as a correct run ends: the expected exit
/// code, one JSON document on stdout whose `exit_code` agrees (where it has
/// one), and what the scenario expects of it. A benchmark of a command that
/// failed early measures nothing.
fn verify_cli(
    scenario: &Scenario,
    run_dir: &measure::RunDir,
    exit_code: Option<i32>,
    workspaces: Option<&workspace::Workspaces>,
) -> Result<()> {
    let stdout = run_dir.read_stdout()?;
    let stderr = || run_dir.stderr_tail();
    let Some(code) = exit_code else {
        bail!("ended by a signal (stderr: {})", stderr());
    };
    if !scenario.exit_codes.contains(&code) {
        bail!(
            "exited {code}, not {:?} (stdout: {}; stderr: {})",
            scenario.exit_codes,
            stdout.chars().take(600).collect::<String>(),
            stderr()
        );
    }
    let json: Value = serde_json::from_str(&stdout).with_context(|| {
        format!(
            "stdout is not one JSON document: {}",
            stdout.chars().take(300).collect::<String>()
        )
    })?;
    if let Some(reported) = json.get("exit_code")
        && reported.as_i64() != Some(i64::from(code))
    {
        bail!("exited {code} but its JSON says exit_code {reported}");
    }
    let empty = workspace::Workspaces {
        clean: PathBuf::new(),
        warnings: PathBuf::new(),
        rule: PathBuf::new(),
        rules: 0,
        disabled_platforms: 0,
        expected_warnings: None,
    };
    if let Some(problem) = (scenario.expect)(&json, workspaces.unwrap_or(&empty)) {
        bail!("{problem}");
    }
    Ok(())
}

/// A plain table of a report, for a terminal.
pub fn table(report: &Report) -> String {
    let mut out = format!(
        "{} engine, scale {}, median of {} runs (after {} warm-up)\n\n",
        report.engine, report.scale, report.runs, report.warmup
    );
    out.push_str(&format!(
        "{:<28} {:>10} {:>12}\n",
        "command", "median", "peak RSS"
    ));
    for result in &report.results {
        match (result.median_s, result.peak_rss_bytes) {
            (Some(median), Some(rss)) => {
                #[expect(
                    clippy::cast_precision_loss,
                    reason = "an RSS in bytes is far below 2^52"
                )]
                let mib = rss as f64 / (1024.0 * 1024.0);
                out.push_str(&format!(
                    "{:<28} {:>8.3} s {:>8.1} MiB\n",
                    result.id, median, mib
                ));
            }
            _ => out.push_str(&format!(
                "{:<28} {}\n",
                result.id,
                result.note.as_deref().unwrap_or("not measured")
            )),
        }
    }
    out
}

fn host() -> Host {
    let cpuinfo = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let cpu_model = cpuinfo
        .lines()
        .find_map(|line| line.strip_prefix("model name"))
        .and_then(|rest| rest.split_once(':'))
        .map(|(_, model)| model.trim().to_owned())
        .or_else(sysctl_cpu_model);
    let meminfo = std::fs::read_to_string("/proc/meminfo").unwrap_or_default();
    let memory_bytes = meminfo
        .lines()
        .find_map(|line| line.strip_prefix("MemTotal:"))
        .and_then(|rest| rest.trim().strip_suffix("kB"))
        .and_then(|kb| kb.trim().parse::<u64>().ok())
        .map(|kb| kb * 1024);
    let runner_image = match (std::env::var("ImageOS"), std::env::var("ImageVersion")) {
        (Ok(os), Ok(version)) => Some(format!("{os} {version}")),
        _ => None,
    };
    Host {
        os: std::env::consts::OS.to_owned(),
        arch: std::env::consts::ARCH.to_owned(),
        cpus: std::thread::available_parallelism().map_or(0, std::num::NonZero::get),
        cpu_model,
        memory_bytes,
        runner_image,
    }
}

/// The CPU model where there is no `/proc/cpuinfo` (macOS).
fn sysctl_cpu_model() -> Option<String> {
    let output = std::process::Command::new("sysctl")
        .args(["-n", "machdep.cpu.brand_string"])
        .output()
        .ok()?;
    let model = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    (output.status.success() && !model.is_empty()).then_some(model)
}

fn git_sha(root: &Path) -> Option<String> {
    let output = std::process::Command::new("git")
        .current_dir(root)
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).trim().to_owned())
}

/// Runs a memory test in a test process of its own, the one way its
/// measurement holds: VmHWM, its reset (`clear_refs`) and the floor a child
/// inherits are the whole process's, so another test allocating or resetting
/// at the same time (plain `cargo test` runs a binary's tests as threads of
/// one process) moves the floor it measures.
///
/// Called first by the test named `test` (`module` is its `module_path!()`):
/// `true` means this process is the test's own and it runs its body; `false`
/// means the test ran, and passed, in a child process of this test binary
/// (`--exact`, one thread), and the caller returns.
#[cfg(all(test, target_os = "linux"))]
#[expect(
    clippy::expect_used,
    reason = "a test helper: a test that cannot run its child fails"
)]
pub(crate) fn measured_alone(module: &str, test: &str) -> bool {
    const ALONE: &str = "XTASK_BENCH_MEMORY_TEST_ALONE";
    let path = format!(
        "{}::{test}",
        module.split_once("::").map_or(module, |(_, rest)| rest)
    );
    if std::env::var_os(ALONE).is_some_and(|alone| alone == path.as_str()) {
        return true;
    }
    let exe = std::env::current_exe().expect("the test binary's path");
    let output = std::process::Command::new(exe)
        .args([path.as_str(), "--exact", "--test-threads=1"])
        .env(ALONE, &path)
        .output()
        .expect("run the memory test in a process of its own");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{path}, alone in its process:\n{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        stdout.contains("1 passed"),
        "{path} did not run alone in its process:\n{stdout}"
    );
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(text: &str) -> Vec<String> {
        text.split_whitespace().map(str::to_owned).collect()
    }

    /// `bench <args>` as the command line parses it.
    fn parse_args(args: &[String]) -> Result<Mode> {
        use clap::Parser;
        #[derive(Parser)]
        struct Cli {
            #[command(flatten)]
            args: BenchArgs,
        }
        Ok(
            Cli::try_parse_from(std::iter::once(&"bench".to_owned()).chain(args))?
                .args
                .mode(),
        )
    }

    #[test]
    fn the_defaults_are_the_rust_engine_at_scale_one_with_five_runs() {
        let Mode::Run(options) = parse_args(&[]).unwrap() else {
            panic!("not a run");
        };
        assert_eq!(options.engine, "rust");
        assert_eq!((options.scale, options.runs, options.warmup), (1, 5, 1));
    }

    #[test]
    fn the_verification_command_lines_parse() {
        let Mode::Run(options) = parse_args(&args("--engine rust --scale 1 --json")).unwrap()
        else {
            panic!("not a run");
        };
        assert!(options.json);
        let Mode::Check(check) =
            parse_args(&args("--check tests/bench/budgets.toml bench.json")).unwrap()
        else {
            panic!("not a check");
        };
        assert_eq!(check.report, PathBuf::from("bench.json"));
        let Mode::Growth(small, large) =
            parse_args(&args("--growth bench.json bench-10.json")).unwrap()
        else {
            panic!("not a comparison");
        };
        assert_eq!(
            (small, large),
            (PathBuf::from("bench.json"), PathBuf::from("bench-10.json"))
        );
    }

    #[test]
    fn bad_arguments_are_refused() {
        for bad in [
            "--engine python",
            "--scale 2",
            "--runs 0",
            "--only nonesuch",
            "--check budgets.toml",
            "--check a b --engine rust",
            "--growth a",
            "--growth a b --check a b",
            "--growth a b --scale 10",
            "--beside a b",
            "--beside a b c --check a b",
            "--beside a b c --growth a b",
            "--beside a b c --previous x",
            "--beside a b c --scale 10",
            "--previous x",
            "--frobnicate",
        ] {
            assert!(parse_args(&args(bad)).is_err(), "{bad}");
        }
    }

    #[test]
    fn every_scenario_id_is_unique_and_named_in_the_budgets() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let text = std::fs::read_to_string(root.join("tests/bench/budgets.toml")).unwrap();
        let budgets = check::Budgets::parse(&text).unwrap();
        let mut ids: Vec<&str> = SCENARIOS.iter().map(|s| s.id).collect();
        ids.sort_unstable();
        ids.dedup();
        assert_eq!(ids.len(), SCENARIOS.len());
        let budgeted: Vec<&str> = budgets.commands.keys().map(String::as_str).collect();
        assert_eq!(ids, budgeted);
    }

    #[test]
    fn the_large_scenario_is_the_typing_one_on_five_thousand_rules() {
        let typing = |id: &str| SCENARIOS.iter().find(|s| s.id == id).unwrap();
        let (small, large) = (
            typing("lsp_editor_typing_latency"),
            typing("lsp_editor_typing_latency_5000"),
        );
        assert_eq!(
            (small.kind, small.input),
            (Kind::LspEditorTyping, Input::Clean)
        );
        assert_eq!(
            (large.kind, large.input),
            (Kind::LspEditorTyping, Input::Large)
        );
        assert_eq!(
            (small.args, small.exit_codes),
            (large.args, large.exit_codes)
        );
        // The oracle never runs a language server.
        assert!(ORACLE_UNMEASURED.contains(&large.id));
        // Ten times the heavy workspace's 500 rules.
        assert_eq!(LARGE_SCALE, 10);
        let counts = crate::corpus::generate::Counts::scaled(f64::from(LARGE_SCALE)).unwrap();
        assert_eq!(counts.rules, 5_000);
    }

    #[test]
    fn rust_runs_the_given_opentide_and_refuses_what_it_would_not_cover() {
        let Mode::Run(mut options) = parse_args(&args("--engine rust")).unwrap() else {
            panic!("not a run");
        };
        let pick = |ids: &[&str]| -> Vec<&'static Scenario> {
            SCENARIOS.iter().filter(|s| ids.contains(&s.id)).collect()
        };
        let cli = pick(&["validate_clean", "lint"]);
        // Without --opentide: this checkout's build, or nothing to build.
        assert_eq!(rust_cli_plan(&cli, &options), Ok(RustCli::Build));
        assert_eq!(
            rust_cli_plan(&pick(&["load"]), &options),
            Ok(RustCli::Neither)
        );
        // With it: that binary, never this checkout's.
        options.opentide = Some(PathBuf::from("/x/opentide"));
        assert_eq!(
            rust_cli_plan(&cli, &options),
            Ok(RustCli::Given(PathBuf::from("/x/opentide")))
        );
        // Scenarios it does not run would measure this checkout's build.
        for ids in [
            &["lint", "load"][..],
            &["lint", "startup"],
            &["lint", "lsp_first_diagnostics"],
        ] {
            let refused = rust_cli_plan(&pick(ids), &options).unwrap_err();
            assert!(refused.contains(ids[1]), "{refused}");
        }
        // Their own overrides cover the language server and the launcher.
        options.lsp = Some(PathBuf::from("/x/opentide-lsp"));
        options.launcher = Some(PathBuf::from("/x/launcher"));
        assert!(
            rust_cli_plan(
                &pick(&["lint", "startup", "lsp_first_diagnostics"]),
                &options
            )
            .is_ok()
        );
        assert!(rust_cli_plan(&pick(&["startup"]), &options).is_err());
    }

    #[test]
    fn rust_runs_what_it_has_and_says_no_rust_yet_for_the_rest() {
        for scenario in SCENARIOS {
            let programs = Programs {
                lsp: Some(Path::new("lsp")),
                load: Some(Path::new("load")),
                ..Programs::default()
            };
            let program = program(scenario, &programs, None);
            match (scenario.kind, program) {
                (_, Program::Missing(why)) if LAUNCHER.contains(&scenario.id) => {
                    assert!(why.starts_with("no launcher"), "{why}");
                }
                (
                    Kind::Lsp
                    | Kind::LspEditor
                    | Kind::LspEditorTyping
                    | Kind::LspEditorRangeTyping
                    | Kind::LspTokensDuringPull,
                    Program::Run(_, args),
                ) => {
                    assert_eq!(args, ["--stdio"]);
                }
                (Kind::Load, Program::Run(bin, args)) => {
                    assert_eq!(bin, Path::new("load"));
                    assert!(args.is_empty());
                }
                (Kind::Cli, Program::Missing(why)) => {
                    assert!(rust_cli(scenario), "{}", scenario.id);
                    assert_eq!(why, "no Rust CLI built");
                }
                (kind, _) => panic!("{}: {kind:?}", scenario.id),
            }
        }
    }

    #[test]
    fn the_budgets_baseline_matches_what_a_default_run_reports() {
        // A default `cargo xtask bench` measures what the recorded oracle
        // medians were measured on: a seed, run count or scale that drifts
        // from theirs would hold it to numbers of another workspace.
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let budgets = check::Budgets::parse(
            &std::fs::read_to_string(root.join("tests/bench/budgets.toml")).unwrap(),
        )
        .unwrap();
        assert_eq!(budgets.baseline.oracle, "opentide 0.23.0");
        assert_eq!(budgets.baseline.engine, "python");
        assert_eq!(budgets.baseline.seed, workspace::SEED);
        let Mode::Run(defaults) = parse_args(&[]).unwrap() else {
            panic!("not a run");
        };
        assert_eq!(
            (
                budgets.baseline.runs,
                budgets.baseline.warmup,
                budgets.baseline.scale
            ),
            (defaults.runs, defaults.warmup, defaults.scale)
        );
        // The digest of the workspace a default run generates.
        let options = crate::corpus::generate::Options {
            platforms: oracle::ORACLE_PLATFORMS,
            ..crate::corpus::generate::Options::new(workspace::SEED)
        };
        assert_eq!(
            budgets.baseline.digest,
            crate::corpus::generate::generate(&options).digest()
        );
        // Its platforms are budgets.toml's, the oracle's, each one the
        // registry's, in the registry's connector order.
        assert_eq!(budgets.baseline.platforms, oracle::ORACLE_PLATFORMS);
        let mut registry = crate::corpus::vocab::PLATFORMS.iter();
        for id in oracle::ORACLE_PLATFORMS {
            assert!(
                registry.any(|known| known == id),
                "{id} is not a platform of the registry, or out of its connector order"
            );
        }
    }

    #[test]
    fn the_deploy_scenario_stays_a_dry_run() {
        let scenario = SCENARIOS.iter().find(|s| s.id == "deploy_dry_run").unwrap();
        assert!(scenario.args.contains(&"--dry-run"), "{:?}", scenario.args);
        let ws = workspace::Workspaces {
            clean: PathBuf::new(),
            warnings: PathBuf::new(),
            rule: PathBuf::new(),
            rules: 0,
            disabled_platforms: 0,
            expected_warnings: None,
        };
        let refused = (scenario.expect)(&serde_json::json!({"dry_run": false, "ok": true}), &ws);
        assert!(refused.is_some());
        assert_eq!(
            (scenario.expect)(&serde_json::json!({"dry_run": true, "ok": true}), &ws),
            None
        );
    }

    #[test]
    fn the_generator_child_reports_blocks_and_digest() {
        assert_eq!(
            Generated::parse("905 5978a2ab7c093587\n"),
            Some(Generated {
                blocks: 905,
                digest: "5978a2ab7c093587".into()
            })
        );
        assert_eq!(Generated::parse("905"), None);
        assert_eq!(Generated::parse("x 5978"), None);
    }

    #[test]
    fn the_rule_placeholder_becomes_the_rule_file() {
        let ws = workspace::Workspaces {
            clean: PathBuf::new(),
            warnings: PathBuf::new(),
            rule: PathBuf::from("objects/rules/a.yaml"),
            rules: 1,
            disabled_platforms: 1,
            expected_warnings: None,
        };
        let scenario = SCENARIOS.iter().find(|s| s.id == "validate_file").unwrap();
        let programs = Programs {
            opentide: Some(Path::new("opentide")),
            ..Programs::default()
        };
        let Program::Run(_, args) = program(scenario, &programs, Some(&ws)) else {
            panic!("the opentide binary runs it");
        };
        assert_eq!(
            args,
            ["--json", "validate", "--file", "objects/rules/a.yaml"]
        );
    }

    #[test]
    fn rust_measures_startup_and_explain_through_the_launcher() {
        let run = |id: &str| {
            let scenario = SCENARIOS.iter().find(|s| s.id == id).unwrap();
            let programs = Programs {
                opentide: Some(Path::new("opentide")),
                launcher: Some(Path::new("launcher")),
                ..Programs::default()
            };
            program(scenario, &programs, None)
        };
        let Program::Launcher(bin, args) = run("startup") else {
            panic!("startup runs the launcher");
        };
        assert_eq!(
            (bin.as_path(), args.as_slice()),
            (Path::new("launcher"), &["--version".into()][..])
        );
        let Program::Launcher(bin, args) = run("explain") else {
            panic!("explain runs the launcher");
        };
        assert_eq!(bin, Path::new("launcher"));
        assert_eq!(args, ["--json", "explain", "vocab_unknown"]);
        let Mode::Run(options) =
            parse_args(&args_of("--engine rust --launcher /x/opentide")).unwrap()
        else {
            panic!("not a run");
        };
        // Resolved as the other paths are: on Windows, onto the current drive.
        let launcher = options.launcher.expect("--launcher is kept");
        assert!(launcher.is_absolute(), "{}", launcher.display());
        assert_eq!(launcher, std::path::absolute("/x/opentide").unwrap());
        assert!(launcher.ends_with(Path::new("x").join("opentide")));
    }

    fn args_of(text: &str) -> Vec<String> {
        text.split_whitespace().map(str::to_owned).collect()
    }

    fn scenario_of(kind: Kind) -> Scenario {
        Scenario {
            kind,
            ..SCENARIOS[0]
        }
    }

    #[test]
    fn the_language_server_is_built_only_for_scenarios_that_drive_it() {
        for kind in [
            Kind::Lsp,
            Kind::LspEditor,
            Kind::LspEditorTyping,
            Kind::LspEditorRangeTyping,
            Kind::LspTokensDuringPull,
        ] {
            assert!(needs_lsp(&[&scenario_of(kind)]), "{kind:?}");
            // One such scenario among others is enough.
            assert!(
                needs_lsp(&[&scenario_of(Kind::Cli), &scenario_of(kind)]),
                "{kind:?}"
            );
        }
        assert!(!needs_lsp(&[]));
        assert!(!needs_lsp(&[
            &scenario_of(Kind::Cli),
            &scenario_of(Kind::Load)
        ]));
    }

    #[test]
    fn an_editor_scenario_sends_the_keystroke_its_kind_names() {
        assert_eq!(keystroke_for(Kind::LspEditorTyping), lsp::Keystroke::Whole);
        assert_eq!(
            keystroke_for(Kind::LspEditorRangeTyping),
            lsp::Keystroke::Range
        );
        assert_eq!(keystroke_for(Kind::LspEditor), lsp::Keystroke::None);
    }

    #[test]
    fn the_editor_note_says_what_each_cycle_sent() {
        assert_eq!(keystroke_phrase(lsp::Keystroke::None), "");
        assert_eq!(
            keystroke_phrase(lsp::Keystroke::Whole),
            "a keystroke, the pull of its document and "
        );
        assert_eq!(
            keystroke_phrase(lsp::Keystroke::Range),
            "a keystroke sent as a range edit, the pull of its document and "
        );
    }

    #[test]
    fn a_rust_run_with_every_program_given_builds_nothing() {
        let cli = SCENARIOS
            .iter()
            .find(|s| s.kind == Kind::Cli && !LAUNCHER.contains(&s.id))
            .unwrap();
        let Mode::Run(options) = parse_args(&args(
            "--engine rust --opentide /given/opentide --lsp /given/lsp --launcher /given/launcher",
        ))
        .unwrap() else {
            panic!("not a run");
        };
        // No `root` is needed: nothing is built or looked up.
        let built = build_programs(&options, Path::new("/none"), &[cli], &Builders::CARGO).unwrap();
        // Given paths are made absolute: `/given` gains a drive on Windows.
        let given = |path: &str| std::path::absolute(path).unwrap();
        assert_eq!(built.opentide, Some(given("/given/opentide")));
        assert_eq!(
            built.oracle,
            Some(given("/given/opentide").display().to_string())
        );
        assert_eq!(built.lsp, Some(given("/given/lsp")));
        assert_eq!(built.launcher, Some(given("/given/launcher")));
        assert_eq!(built.load, None);
    }

    #[test]
    fn the_heavy_workspace_is_generated_from_the_scale_and_the_oracle_platforms() {
        // Scale 2: the generator's own default counts are scale 1's.
        let generated = generate_here(2, None).unwrap();
        let expected = crate::corpus::generate::generate(&crate::corpus::generate::Options {
            counts: crate::corpus::generate::Counts::scaled(2.0).unwrap(),
            platforms: oracle::ORACLE_PLATFORMS,
            ..crate::corpus::generate::Options::new(workspace::SEED)
        });
        assert_eq!(generated.digest, expected.digest());
        let blocks: usize = expected
            .family(crate::corpus::workspace::Family::Rule)
            .map(|rule| rule.platforms.len())
            .sum();
        assert!(blocks > 0);
        assert_eq!(generated.blocks, blocks);
    }

    #[test]
    fn a_rust_run_takes_the_checkouts_console_script_when_it_is_installed() {
        let cli = SCENARIOS
            .iter()
            .find(|s| s.kind == Kind::Cli && !LAUNCHER.contains(&s.id))
            .unwrap();
        let Mode::Run(options) =
            parse_args(&args("--engine rust --opentide /given/opentide")).unwrap()
        else {
            panic!("not a run");
        };
        let root = tempfile::tempdir().unwrap();
        let none = build_programs(&options, root.path(), &[cli], &Builders::CARGO).unwrap();
        assert_eq!(none.launcher, None);
        let script = root.path().join(".venv").join("bin").join("opentide");
        std::fs::create_dir_all(script.parent().unwrap()).unwrap();
        std::fs::write(&script, "").unwrap();
        let found = build_programs(&options, root.path(), &[cli], &Builders::CARGO).unwrap();
        assert_eq!(found.launcher, Some(script));
    }

    fn recorded(tag: &'static str) -> fn(&Path) -> Result<PathBuf> {
        match tag {
            "cli" => |_| Ok(PathBuf::from("/built/cli")),
            "load" => |_| Ok(PathBuf::from("/built/load")),
            _ => |_| Ok(PathBuf::from("/built/lsp")),
        }
    }

    fn recorders() -> Builders {
        Builders {
            cli: recorded("cli"),
            load: recorded("load"),
            lsp: recorded("lsp"),
        }
    }

    fn rust_options(rest: &str) -> Options {
        let Mode::Run(options) = parse_args(&args(&format!("--engine rust {rest}"))).unwrap()
        else {
            panic!("not a run");
        };
        options
    }

    fn first_of(kind: Kind) -> &'static Scenario {
        SCENARIOS.iter().find(|s| s.kind == kind).unwrap()
    }

    #[test]
    fn the_load_program_is_built_only_for_a_run_that_selects_the_load_scenario() {
        let options = rust_options("");
        let none = Path::new("/none");
        let with = build_programs(&options, none, &[first_of(Kind::Load)], &recorders()).unwrap();
        assert_eq!(with.load, Some(PathBuf::from("/built/load")));
        let without = build_programs(&options, none, &[first_of(Kind::Lsp)], &recorders()).unwrap();
        assert_eq!(without.load, None);
    }

    #[test]
    fn the_language_server_is_built_for_an_lsp_scenario_when_none_is_given() {
        let options = rust_options("");
        let none = Path::new("/none");
        let built = build_programs(&options, none, &[first_of(Kind::Lsp)], &recorders()).unwrap();
        assert_eq!(built.lsp, Some(PathBuf::from("/built/lsp")));
        // No LSP scenario selected: nothing to build.
        let cli = first_of(Kind::Cli);
        let built = build_programs(&options, none, &[cli], &recorders()).unwrap();
        assert_eq!(built.lsp, None);
    }

    #[test]
    fn only_the_tokens_during_pull_scenario_measures_the_tokens_wait() {
        assert!(measures_tokens_during_pull(Kind::LspTokensDuringPull));
        for kind in [
            Kind::LspEditor,
            Kind::LspEditorTyping,
            Kind::LspEditorRangeTyping,
            Kind::Lsp,
        ] {
            assert!(!measures_tokens_during_pull(kind), "{kind:?}");
        }
    }
}
