//! `cargo xtask fuzz`: build and run the coverage-guided engine (ADR 0020, #2761).
//!
//! `build` compiles `opentide-fuzz-engine` once, for every target, with the
//! `fuzz` profile and SanitizerCoverage on the crates under test ([`wrapper`]).
//! `run` fuzzes one target, `list` names them and `smoke` is CI's check that the
//! engine still finds what it should.

pub mod smoke;
pub mod wrapper;

use anyhow::{Context, Result, bail};
use clap::{Args, Subcommand};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The engine's package, which is also its binary's name.
pub const ENGINE: &str = "opentide-fuzz-engine";

/// `cargo xtask fuzz`'s commands.
#[derive(Debug, Subcommand)]
pub enum Cmd {
    /// Build the engine, instrumented, for every target (profile `fuzz`)
    ///
    /// Sets RUSTC_WORKSPACE_WRAPPER to this binary: every workspace crate gets
    /// `--cfg fuzzing`, and the `opentide_*` crates under test get SanitizerCoverage
    /// (OPENTIDE_FUZZ_INSTRUMENT, a comma-separated list of crate names, narrows
    /// them). The binary is written to `target/<host>/fuzz/opentide-fuzz-engine`.
    Build,
    /// Fuzz one target until the time is up or it crashes
    ///
    /// Builds first. The corpus and the crashes go to `--out` (by default
    /// `target/fuzz-out/<target>`). Exit status: 0 the time ran out, 1 the target
    /// crashed or timed out (the input is in `<out>/crashes`), 2 the run could not happen.
    Run(RunArgs),
    /// Print the name of each target the engine links
    List,
    /// The engine's check for CI: `magic` is solved from a fixed seed within 60 s,
    /// and `kql` runs for 30 s without a crash
    Smoke(smoke::SmokeArgs),
}

/// `cargo xtask fuzz run`'s arguments.
#[derive(Debug, Args)]
pub struct RunArgs {
    /// The target (see `fuzz list`)
    pub target: String,
    /// How long to fuzz, in minutes
    #[arg(long, default_value_t = 1.0)]
    pub minutes: f64,
    /// The engine's random seed, for a reproducible run
    #[arg(long)]
    pub seed: Option<u64>,
    /// Where the corpus and the crashes go
    #[arg(long, value_name = "DIR")]
    pub out: Option<PathBuf>,
}

/// Runs a command: its exit code.
///
/// # Errors
/// When cargo or the engine cannot run.
pub fn run(command: &Cmd) -> Result<u8> {
    match command {
        Cmd::Build => build().map(|_| 0),
        Cmd::Run(args) => run_target(args),
        Cmd::List => list().map(|()| 0),
        Cmd::Smoke(args) => smoke::run(args),
    }
}

/// The host triple, from the output of `rustc -vV`.
#[must_use]
pub fn host_triple(version_output: &str) -> Option<&str> {
    version_output
        .lines()
        .find_map(|line| line.strip_prefix("host: "))
        .map(str::trim)
}

/// The seconds `minutes` is, rounded up to a whole second and at least one.
#[must_use]
pub fn seconds(minutes: f64) -> u64 {
    // A float of a few minutes: the cast keeps its whole seconds.
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "the value is clamped to [1, 1e9] first"
    )]
    let whole = (minutes * 60.0).ceil().clamp(1.0, 1e9) as u64;
    whole
}

/// What `cargo metadata` says about the workspace.
struct Workspace {
    root: PathBuf,
    target_directory: PathBuf,
    /// Each member package's directory.
    members: Vec<PathBuf>,
}

fn workspace() -> Result<Workspace> {
    let output = Command::new(cargo())
        .args(["metadata", "--format-version", "1", "--no-deps", "--locked"])
        .stderr(Stdio::inherit())
        .output()
        .context("run cargo metadata")?;
    if !output.status.success() {
        bail!("cargo metadata failed ({})", output.status);
    }
    let metadata: serde_json::Value =
        serde_json::from_slice(&output.stdout).context("parse the cargo metadata")?;
    let field = |name: &str| {
        metadata
            .get(name)
            .and_then(serde_json::Value::as_str)
            .map(PathBuf::from)
            .with_context(|| format!("cargo metadata names no {name}"))
    };
    let members = metadata
        .get("packages")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|package| package.get("manifest_path")?.as_str())
        .filter_map(|manifest| Path::new(manifest).parent().map(Path::to_path_buf))
        .collect();
    Ok(Workspace {
        root: field("workspace_root")?,
        target_directory: field("target_directory")?,
        members,
    })
}

fn cargo() -> std::ffi::OsString {
    std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into())
}

fn host() -> Result<String> {
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let output = Command::new(rustc)
        .arg("-vV")
        .output()
        .context("run rustc -vV")?;
    let text = String::from_utf8_lossy(&output.stdout);
    host_triple(&text)
        .map(str::to_string)
        .context("rustc -vV names no host")
}

/// Builds the engine, and returns the binary's path.
///
/// # Errors
/// When cargo fails or cannot run.
pub fn build() -> Result<PathBuf> {
    let workspace = workspace()?;
    let triple = host()?;
    let me = std::env::current_exe().context("find this binary, to be the wrapper")?;
    // Cargo's fingerprint does not see OPENTIDE_FUZZ_INSTRUMENT, so another list on the same
    // target directory would reuse the first list's artifacts and say `Finished`. Each list
    // builds in a directory of its own (the default list in the usual one).
    let instrument =
        wrapper::parse_instrument(std::env::var(wrapper::INSTRUMENT_VAR).ok().as_deref());
    let target_directory = target_directory_for(&workspace.target_directory, instrument.as_deref());
    let mut command = Command::new(cargo());
    command.env("CARGO_TARGET_DIR", &target_directory);
    command
        .current_dir(&workspace.root)
        .args([
            "build",
            "--locked",
            "--profile",
            "fuzz",
            "-p",
            ENGINE,
            "--target",
            &triple,
        ])
        .env(wrapper::WRAPPER_VAR, "1");
    // A compiler cache (CI's sccache) cannot cache a call that goes through the workspace
    // wrapper (`sccache xtask rustc ...`): xtask is the outer wrapper then, and runs the
    // cache itself (wrapper.rs).
    match std::env::var_os("RUSTC_WRAPPER").filter(|cache| !cache.is_empty()) {
        Some(cache) => {
            let members = std::env::join_paths(&workspace.members)
                .context("a workspace directory has a path separator in its name")?;
            command
                .env("RUSTC_WRAPPER", &me)
                .env_remove("RUSTC_WORKSPACE_WRAPPER")
                .env(wrapper::CACHE_VAR, cache)
                .env(wrapper::MEMBERS_VAR, members);
        }
        None => {
            command
                .env("RUSTC_WORKSPACE_WRAPPER", &me)
                .env_remove(wrapper::CACHE_VAR)
                .env_remove(wrapper::MEMBERS_VAR);
        }
    }
    let status = command.status().context("run cargo build")?;
    if !status.success() {
        bail!("cargo build of {ENGINE} failed ({status})");
    }
    let binary = target_directory.join(&triple).join("fuzz").join(ENGINE);
    if !binary.is_file() {
        bail!("{} was not built", binary.display());
    }
    Ok(binary)
}

/// Where a build with this instrument list goes: `base` for the default (every `opentide_*`
/// crate), else `<base>/fuzz-instrument/<names>-<hash>`: a list is a set (sorted, without
/// repeats, as `parse_instrument` gives it), and two sets never share a directory.
#[must_use]
pub fn target_directory_for(base: &Path, instrument: Option<&[String]>) -> PathBuf {
    let Some(names) = instrument else {
        return base.to_path_buf();
    };
    let joined = names.join(",");
    let hash = crate::files::sha256_hex(joined.as_bytes());
    let label: String = if names.is_empty() {
        "none".to_string()
    } else {
        joined
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == ',')
            .take(40)
            .collect()
    };
    base.join("fuzz-instrument").join(format!(
        "{}-{}",
        label.replace(',', "+"),
        hash.get(..12).unwrap_or(&hash)
    ))
}

/// The engine's names, one per line of `--list`.
fn list() -> Result<()> {
    let binary = build()?;
    let status = Command::new(binary)
        .arg("--list")
        .status()
        .context("run the engine")?;
    if !status.success() {
        bail!("the engine failed ({status})");
    }
    Ok(())
}

/// The files in `<out>/crashes`: what the run found.
///
/// # Errors
/// When the directory exists and cannot be read.
pub fn crashes(out: &Path) -> Result<Vec<PathBuf>> {
    let dir = out.join("crashes");
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut files = Vec::new();
    for entry in std::fs::read_dir(&dir).with_context(|| dir.display().to_string())? {
        let path = entry?.path();
        let hidden = path
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|n| n.starts_with('.'));
        if path.is_file() && !hidden {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

/// What a run of the engine did.
#[derive(Debug)]
pub struct Outcome {
    /// The engine's exit status, if it ended normally.
    pub code: Option<i32>,
    /// The inputs it saved as crashes.
    pub crashes: Vec<PathBuf>,
}

/// Runs the engine on `target` for `seconds`, with its output on this one's.
///
/// # Errors
/// When the engine cannot be started.
pub fn run_engine(
    binary: &Path,
    target: &str,
    seconds: u64,
    seed: Option<u64>,
    out: &Path,
    seed_files: &[PathBuf],
) -> Result<Outcome> {
    let mut command = Command::new(binary);
    command
        .arg(target)
        .args(["--seconds", &seconds.to_string()])
        .arg("--out")
        .arg(out);
    if let Some(seed) = seed {
        command.args(["--seed", &seed.to_string()]);
    }
    command.args(seed_files);
    let status = command.status().context("run the engine")?;
    Ok(Outcome {
        code: status.code(),
        crashes: crashes(out)?,
    })
}

fn run_target(args: &RunArgs) -> Result<u8> {
    let workspace = workspace()?;
    let binary = build()?;
    let out = args.out.clone().unwrap_or_else(|| {
        workspace
            .target_directory
            .join("fuzz-out")
            .join(&args.target)
    });
    let outcome = run_engine(
        &binary,
        &args.target,
        seconds(args.minutes),
        args.seed,
        &out,
        &[],
    )?;
    Ok(report(&outcome, &out))
}

/// Prints what a run found and returns the exit code.
fn report(outcome: &Outcome, out: &Path) -> u8 {
    if !outcome.crashes.is_empty() {
        for file in &outcome.crashes {
            eprintln!("fuzz: the target failed on {}", file.display());
        }
        return 1;
    }
    match outcome.code {
        Some(0) => 0,
        code => {
            eprintln!(
                "fuzz: the engine ended with {code:?} and saved no crash under {}",
                out.display()
            );
            2
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_host_is_read_from_the_version_output() {
        let text = "rustc 1.99.1 (58cf8f9c3 2026-10-13)\nbinary: rustc\nhost: x86_64-unknown-linux-gnu\nrelease: 1.99.1\n";
        assert_eq!(host_triple(text), Some("x86_64-unknown-linux-gnu"));
        assert_eq!(host_triple("nothing"), None);
    }

    #[test]
    fn minutes_become_whole_seconds_of_at_least_one() {
        assert_eq!(seconds(2.0), 120);
        assert_eq!(seconds(0.5), 30);
        assert_eq!(seconds(0.0), 1);
        assert_eq!(seconds(-3.0), 1);
        assert_eq!(seconds(0.001), 1);
        assert_eq!(seconds(f64::INFINITY), 1_000_000_000);
    }

    #[test]
    fn crashes_are_the_visible_files_of_the_crashes_directory() -> Result<()> {
        let out = tempfile::tempdir()?;
        assert!(crashes(out.path())?.is_empty());
        std::fs::create_dir(out.path().join("crashes"))?;
        assert!(crashes(out.path())?.is_empty());
        std::fs::write(out.path().join("crashes/b"), b"x")?;
        std::fs::write(out.path().join("crashes/a"), b"x")?;
        std::fs::write(out.path().join("crashes/.hidden"), b"x")?;
        std::fs::create_dir(out.path().join("crashes/dir"))?;
        let names: Vec<_> = crashes(out.path())?
            .iter()
            .filter_map(|path| path.file_name()?.to_str().map(str::to_string))
            .collect();
        assert_eq!(names, ["a", "b"]);
        Ok(())
    }

    #[test]
    fn a_run_reports_a_crash_before_its_exit_code() {
        let out = Path::new("out");
        let clean = Outcome {
            code: Some(0),
            crashes: Vec::new(),
        };
        assert_eq!(report(&clean, out), 0);
        let crashed = Outcome {
            code: Some(134),
            crashes: vec![PathBuf::from("out/crashes/x")],
        };
        assert_eq!(report(&crashed, out), 1);
        let lost = Outcome {
            code: Some(134),
            crashes: Vec::new(),
        };
        assert_eq!(report(&lost, out), 2);
        let killed = Outcome {
            code: None,
            crashes: Vec::new(),
        };
        assert_eq!(report(&killed, out), 2);
    }

    #[test]
    fn each_instrument_set_builds_in_a_directory_of_its_own() {
        let base = Path::new("/t");
        let list = |text: &str| wrapper::parse_instrument(Some(text));
        assert_eq!(target_directory_for(base, None), base);
        let kql = target_directory_for(base, list("opentide-kql").as_deref());
        let spl = target_directory_for(base, list("opentide_spl").as_deref());
        let none = target_directory_for(base, list("none").as_deref());
        assert_ne!(kql, base);
        assert!(kql.starts_with("/t/fuzz-instrument"));
        assert_eq!(
            [&kql, &spl, &none]
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            3,
            "{kql:?} {spl:?} {none:?}"
        );
        // The same set, spelled another way, is the same directory.
        let again = target_directory_for(base, list("opentide_kql, opentide-kql").as_deref());
        assert_eq!(kql, again);
        let both = target_directory_for(base, list("opentide-kql,opentide-spl").as_deref());
        let reversed = target_directory_for(base, list("opentide-spl,opentide-kql").as_deref());
        assert_eq!(both, reversed);
        // An empty value is the default.
        assert_eq!(target_directory_for(base, list("").as_deref()), base);
    }

    #[test]
    fn the_commands_parse() {
        let run: Cmd =
            crate::parse_subcommand(&["run", "kql", "--minutes", "2", "--seed", "9"]).expect("run");
        let Cmd::Run(args) = run else {
            panic!("not run")
        };
        assert_eq!((args.target.as_str(), args.seed), ("kql", Some(9)));
        assert!((args.minutes - 2.0).abs() < f64::EPSILON);
        assert!(matches!(
            crate::parse_subcommand::<Cmd>(&["build"]),
            Ok(Cmd::Build)
        ));
        assert!(matches!(
            crate::parse_subcommand::<Cmd>(&["list"]),
            Ok(Cmd::List)
        ));
        assert!(crate::parse_subcommand::<Cmd>(&["run"]).is_err());
    }
}
