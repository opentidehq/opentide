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
//! Cargo's timing report then gives each crate's proving time ([`timings`]),
//! printed slowest first and, with `--budget`, held to its budget.

pub mod compare;
pub mod doc;
pub mod fmt;
pub mod migrate;
pub mod pin;
pub mod scope;
pub mod timings;
pub mod unsafe_gate;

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
    /// Only check that the pin, the root Cargo.toml and the crates agree;
    /// runs no Verus
    #[arg(long)]
    pub check: bool,
    /// Hold each crate's proving time to its budget in FILE
    /// (tests/bench/verus.toml): a crate past it fails the run
    #[arg(long, value_name = "FILE")]
    pub budget: Option<PathBuf>,
    /// Write the crates' proving times into FILE's `[budget]` table, keeping
    /// the crates this run did not prove
    #[arg(long, value_name = "FILE", conflicts_with = "check")]
    pub record: Option<PathBuf>,
    /// Prove the crates at this git revision too, in a copy of its tree, and
    /// fail unless each crate's `verification results:: N verified` line is
    /// the same there and in the working tree: a refactor of verified code
    /// (`cargo xtask verus-migrate`) loses no obligation and adds none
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
    let metadata = cargo_metadata()?;
    let root = workspace_root(&metadata)?;
    let pin = Pin::read(&root)?;
    let manifest = read(&root.join("Cargo.toml"))?;
    let lock = read(&root.join("Cargo.lock"))?;
    let problems = check(&pin, &manifest, &lock, &opted_in(&metadata)?)?;
    for problem in &problems {
        println!("verify: {problem}");
    }
    if !problems.is_empty() {
        return Ok(false);
    }
    let crates = select(&pin, &args.packages)?;
    let budgets = args
        .budget
        .as_deref()
        .map(|path| {
            timings::Budgets::parse(&read(path)?).with_context(|| path.display().to_string())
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
    let (status, output) = cargo_verus(&root, &target, &pin, &crates)?;
    let seconds = started.elapsed().as_secs_f64();
    let names = crates.join(", ");
    if !status.success() {
        // A run that ended for another reason proved nothing and refuted nothing.
        if !refuses(&output, &crates) {
            bail!("{names}: Verus could not finish ({status})");
        }
        println!("verify: {names}: FAILED in {seconds:.1} s ({status})");
        return Ok(false);
    }
    println!("verify: {names} proved in {seconds:.1} s");
    let times = timings::read_report(&target, since)?;
    let (table, within) = timings::report(&times, &crates, budgets.as_ref())?;
    println!("verify: each crate's proving time, slowest first:\n{table}");
    if let Some(path) = &args.record {
        let text = read(path)?;
        let recorded = timings::record(&text, &times, &crates)?;
        std::fs::write(path, recorded).with_context(|| format!("write {}", path.display()))?;
        println!(
            "verify: recorded {} crates' times in {}",
            crates.len(),
            path.display()
        );
    }
    if !within {
        println!(
            "verify: a crate's proving time is past its budget's limit: profile it \
             (`cargo xtask verify -p <crate>`, Verus's --time-expanded) or, if the growth is \
             wanted, record it with --record and say why in the pull request"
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

/// One `cargo verus focus` over `crates`: its status and what it printed.
fn cargo_verus(
    root: &Path,
    target: &Path,
    pin: &Pin,
    crates: &[&str],
) -> Result<(std::process::ExitStatus, String)> {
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
        .arg("--timings");
    // Its output is read through a pipe: keep a terminal's colours.
    if std::io::stderr().is_terminal() {
        command.env("CARGO_TERM_COLOR", "always");
    }
    compare::tee(command).with_context(|| {
        format!(
            "run cargo verus (is Verus {} on PATH? scripts/verus-install.sh)",
            pin.verus.release
        )
    })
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
