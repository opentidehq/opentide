//! `cargo xtask verify`: the Verus proofs of the workspace's verified crates
//! (#2588, `.agents/skills/verus/SKILL.md`).
//!
//! The driver lives apart from xtask (#2716): xtask links the command line,
//! the language server and the rest of the workspace, a build of minutes
//! before Verus could start. CI's proof job runs this package alone
//! (`cargo run -p xtask-verus`), and `cargo xtask verify` calls the same
//! [`run`].
//!
//! It checks that the pin and the workspace agree ([`pin::check`]), then runs
//! `cargo verus focus` once, on the crates selected: Verus proves those crates
//! and compiles everything below them without proving it again: their
//! verified dependencies, and `vstd`, which the pinned Verus release proves
//! (`docs/internal/proofs.md`, trusted base). `cargo verus verify` would prove
//! `vstd`'s 2,357 obligations again on every run, twice in CI. A change to a
//! verified crate selects it and every verified crate above it
//! (`scripts/ci/changes.py`), and a push proves every one, so each proof is
//! checked whenever its code or anything it reads changes.
//!
//! Cargo's timing report then gives each crate's proving time ([`timings`]) and
//! Verus's own the solver's work for it ([`work`]), printed slowest first and,
//! with `--budget`, the work held to its budget ([`budgets`]). What the run warns of is
//! printed once for each place, and a crate with a warning fails the run ([`warnings`]).

pub mod asked;
pub mod budgets;
pub mod compare;
pub mod doc;
pub mod fmt;
pub mod functions;
pub mod invariants;
pub mod parts;
pub mod pin;
pub mod reasons;
pub mod scope;
pub mod timings;
pub mod unsafe_gate;
pub mod warnings;
pub mod work;

pub use doc::DocArgs;
pub use fmt::FmtArgs;
pub use pin::{Pin, check, opted_in, select};
pub use scope::ScopeArgs;

use anyhow::{Context, Result, bail};
use clap::Args;
use std::ffi::OsString;
use std::io::IsTerminal as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask verify`'s arguments.
#[derive(Debug, Args)]
pub struct VerifyArgs {
    /// Prove this crate only (repeatable); by default every crate
    /// xtask/verus.toml lists. Its verified dependencies are compiled, not
    /// proved again
    #[arg(short = 'p', long = "package", value_name = "CRATE")]
    pub packages: Vec<String>,
    /// Prove only this part (from 1) of the one crate given with -p, which
    /// xtask/verus.toml's `[parts]` splits: its modules, held to the budget
    /// of `<crate>:<part>`. A crate split in parts takes one job of CI for each
    #[arg(long, value_name = "N", requires = "packages", conflicts_with_all = ["check", "compare"])]
    pub part: Option<usize>,
    /// Prove only the modules written in this source file of the one crate given with -p
    /// (`crates/x/src/a.rs`, repeatable). Enough for a change inside a function's body, as the
    /// nightly's mutants are, and not for one of a contract or a specification, which other
    /// modules use. Never for CI's proofs
    #[arg(long = "file", value_name = "PATH", requires = "packages",
          conflicts_with_all = ["check", "compare", "part", "budget", "record"])]
    pub files: Vec<String>,
    /// Only check that the pin, the root Cargo.toml and the crates agree;
    /// runs no Verus
    #[arg(long)]
    pub check: bool,
    /// Hold the solver's work for each crate to its budget in FILE
    /// (tests/bench/verus.toml): a crate past it fails the run
    #[arg(long, value_name = "FILE")]
    pub budget: Option<PathBuf>,
    /// Write the solver's work for each crate into FILE's `[budget]` table,
    /// keeping the crates this run did not prove
    #[arg(long, value_name = "FILE", conflicts_with = "check")]
    pub record: Option<PathBuf>,
    /// Print the warnings of the crates and pass all the same. For a changed copy whose proof is
    /// the question (the nightly's mutants: one may leave an argument unused), never for CI's
    /// proofs
    #[arg(long, conflicts_with_all = ["check", "compare"])]
    pub allow_warnings: bool,
    /// Prove the crates at this git revision too, in a copy of its tree, and
    /// fail unless each crate's `verification results:: N verified` line is
    /// the same there and in the working tree: a refactor of verified code
    /// loses no obligation and adds none
    #[arg(long, value_name = "REV", conflicts_with_all = ["check", "record", "budget"])]
    pub compare: Option<String>,
    /// With `--compare`, also hold the erased build to the revision's: the
    /// crate's macro expansion under a normal build holds the same items
    /// (`rustc -Zunpretty=expanded`, an `impl` split in two read as one)
    #[arg(long, requires = "compare")]
    pub erased: bool,
}

/// Runs `cargo xtask verify`: whether every proof holds (and every crate is
/// within its budget). An error is a run that could not happen.
pub fn run(args: &VerifyArgs) -> Result<bool> {
    asked::deep(|| verify(args))?
}

/// [`run`], on the thread it starts: the parts and `--compare` read sources.
fn verify(args: &VerifyArgs) -> Result<bool> {
    let metadata = cargo_metadata()?;
    let root = workspace_root(&metadata)?;
    let pin = Pin::read(&root)?;
    let manifest = read(&root.join("Cargo.toml"))?;
    let lock = read(&root.join("Cargo.lock"))?;
    let mut problems = check(&pin, &manifest, &lock, &opted_in(&metadata)?)?;
    problems.extend(parts::check(&pin, &root)?);
    problems.extend(warnings::check(&pin));
    for problem in &problems {
        println!("verify: {problem}");
    }
    if !problems.is_empty() {
        return Ok(false);
    }
    let crates = select(&pin, &args.packages)?;
    let chosen = match args.part {
        Some(number) => Some(parts::choose(&pin, &root, &crates, number)?),
        None if args.files.is_empty() => None,
        None => Some(parts::of_files(&root, &crates, &args.files)?),
    };
    if args.record.is_some()
        && chosen.is_none()
        && crates.iter().any(|name| parts::count(&pin, name) > 1)
    {
        bail!(
            "--record on a crate that xtask/verus.toml splits in parts records each part: \
             give one -p and --part N"
        );
    }
    let budgets = args
        .budget
        .as_deref()
        .map(|path| {
            budgets::Budgets::parse(&read(path)?).with_context(|| path.display().to_string())
        })
        .transpose()?;
    if args.check {
        println!(
            "verify: xtask/verus.toml agrees with the workspace (Verus {}, {} crates)",
            pin.verus.release,
            pin.crates.verified.len()
        );
        return Ok(true);
    }
    // Verus's driver compiles every crate with its own Rust release: its
    // artefacts live apart from the normal build's.
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map_or_else(|| root.join("target"), PathBuf::from)
        .join("verus");
    if let Some(rev) = &args.compare {
        let plan = compare::Plan {
            root: &root,
            target: &target,
            pin: &pin,
            crates: &crates,
            rev,
            erased: args.erased,
        };
        return compare::run(&plan);
    }
    let started = std::time::Instant::now();
    let since = std::time::SystemTime::now();
    let extra = chosen.as_ref().map_or(&[][..], |part| part.args.as_slice());
    let (status, output, places) = cargo_verus(&root, &target, &pin, &crates, extra)?;
    let printed = work::split(&output.stdout);
    eprint!("{}", printed.rest);
    let seconds = started.elapsed().as_secs_f64();
    let names = chosen
        .as_ref()
        .map_or_else(|| crates.join(", "), |part| part.unit.clone());
    if !status.success() {
        // A run that ended for another reason proved nothing and refuted nothing.
        if !refuses(&output.all, &crates) {
            bail!("{names}: Verus could not finish ({status})");
        }
        println!("verify: {names}: FAILED in {seconds:.1} s ({status})");
        return Ok(false);
    }
    println!("verify: {names} proved in {seconds:.1} s");
    let mut measured = budgets::Measured {
        times: timings::read_report(&target, since)?,
        work: work::read(&printed.reports)?,
        mixed: printed.mixed,
    };
    // A part is reported and held to its budget under its own name.
    let unit_names: Vec<&str> = chosen
        .as_ref()
        .map_or_else(|| crates.clone(), |part| vec![part.unit.as_str()]);
    if let Some(part) = &chosen {
        measured.rename(crates[0], &part.unit);
    }
    let within = show(args, &measured, &unit_names, budgets.as_ref())?;
    let whole = if chosen.is_some() { &[][..] } else { &crates };
    let (said, clean) = warnings::judge(&places, &pin.warnings, whole);
    print!("{said}");
    Ok(within && (clean || args.allow_warnings))
}

/// Prints the proved crates' (or parts') time and work against their budgets, records the work
/// when `--record` asks, and says whether every one is within its limit.
fn show(
    args: &VerifyArgs,
    measured: &budgets::Measured,
    unit_names: &[&str],
    budgets: Option<&budgets::Budgets>,
) -> Result<bool> {
    let (table, within) = budgets::report(measured, unit_names, budgets)?;
    println!(
        "verify: each crate's proving time and the solver's work for it (millions of units), \
         slowest first:\n{table}"
    );
    if let Some(path) = &args.record {
        let text = read(path)?;
        let recorded = budgets::record(&text, &measured.work, unit_names)?;
        std::fs::write(path, recorded).with_context(|| format!("write {}", path.display()))?;
        println!(
            "verify: recorded the solver's work for {} crates in {}",
            unit_names
                .iter()
                .filter(|&&name| measured.work.contains_key(name))
                .count(),
            path.display()
        );
    }
    if !within {
        println!(
            "verify: the solver's work for a crate is past its budget's limit (the functions \
             above cost the most): make its proof cheaper or, if the growth is wanted, record it \
             with --record and say why in the pull request. The count is the same on every \
             Linux x86_64 machine, so `cargo xtask verify -p <crate>` shows it too"
        );
    }
    Ok(within)
}

/// Whether a failed run's output says that Verus refused one of `crates`: cargo counts the
/// errors reported in its code (``error: could not compile `x` (lib) due to 1 previous error``),
/// a proof that does not hold and code Verus does not take alike. It counts none when the
/// compiler or the solver died, when a crate below did not compile, and when Verus is not
/// installed; a full disk is an error it does count, and no verdict on the code.
fn refuses(output: &str, crates: &[&str]) -> bool {
    !output.contains("No space left on device")
        && output.lines().any(|line| {
            line.contains(" due to ")
                && crates
                    .iter()
                    .any(|name| line.contains(&format!("could not compile `{name}`")))
        })
}

/// One `cargo verus focus` over `crates`: its status and what it printed, which is echoed but for
/// its standard output, the crates' reports ([`work::split`]), and for what it says again; and the
/// places it warned of.
fn cargo_verus(
    root: &Path,
    target: &Path,
    pin: &Pin,
    crates: &[&str],
    verus_args: &[String],
) -> Result<(std::process::ExitStatus, compare::Printed, warnings::Places)> {
    let mut command = Command::new("cargo");
    // rustup's `cargo`, not $CARGO (the workspace toolchain's own cargo, which
    // `cargo xtask` and `cargo run` run under): `cargo verus` must run on the
    // Rust release Verus runs on, never the workspace's rust-toolchain.toml.
    command
        .current_dir(root)
        .env("RUSTUP_TOOLCHAIN", &pin.verus.rust)
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("RUSTC_WRAPPER")
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .args(["verus", "focus", "--locked"]);
    for name in crates {
        command.args(["-p", name]);
    }
    command
        .arg("--target-dir")
        .arg(target)
        // Forwarded to cargo: each unit's time, for the per-crate report.
        .arg("--timings")
        .arg("--")
        .args(work::REPORT_ARGS)
        .args(verus_args);
    if crates.iter().any(|name| pin.parts.contains_key(*name)) {
        command.args(["--rlimit", parts::SPLIT_RLIMIT]);
    }
    // Its output is read through a pipe: keep a terminal's colours.
    if std::io::stderr().is_terminal() {
        command.env("CARGO_TERM_COLOR", "always");
    }
    let mut reader = warnings::Reader::new(root);
    let (status, printed) = compare::tee(command, |is_stdout, line| {
        if !is_stdout {
            for line in reader.line(line) {
                eprintln!("{line}");
            }
        }
    })
    .with_context(|| {
        format!(
            "run cargo verus (is Verus {} on PATH? scripts/verus-install.sh)",
            pin.verus.release
        )
    })?;
    let (rest, places) = reader.finish();
    for line in rest {
        eprintln!("{line}");
    }
    Ok((status, printed, places))
}

/// The `workspace_root` of `cargo metadata`'s document.
fn workspace_root(metadata: &str) -> Result<PathBuf> {
    serde_json::from_str::<serde_json::Value>(metadata)
        .context("parse the cargo metadata")?
        .get("workspace_root")
        .and_then(serde_json::Value::as_str)
        .map(PathBuf::from)
        .context("cargo metadata names no workspace_root")
}

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("read {}", path.display()))
}

/// `cargo metadata --format-version 1 --no-deps` of the workspace this runs in.
pub(crate) fn cargo_metadata() -> Result<String> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let mut command = Command::new(&cargo);
    command.args(["metadata", "--format-version", "1", "--no-deps"]);
    let output = command
        .output()
        .with_context(|| format!("run {} metadata", cargo.to_string_lossy()))?;
    if !output.status.success() {
        bail!(
            "cargo metadata failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        );
    }
    String::from_utf8(output.stdout).context("cargo metadata printed something other than UTF-8")
}
