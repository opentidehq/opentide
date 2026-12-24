//! `cargo xtask fuzz`: build and run the coverage-guided engine (ADR 0020, #2761).
//!
//! `build` compiles `opentide-fuzz-engine` once, for every target, with the
//! `fuzz` profile and SanitizerCoverage on the crates under test ([`wrapper`]).
//! `run` fuzzes one target on several cores for a time (starting the engine again after a
//! crash, #2762), `list` names the targets and `smoke` is CI's check that the engine still finds
//! what it should. `replay` runs a corpus through the uninstrumented replay, `cmin` cuts a corpus
//! to the smallest input for each edge and `triage` groups crashes by signature and minimises
//! one of each. The commands that need the target's coverage or a process to survive its crash
//! (`run`, `cmin`, `triage`) are the engine's own (`opentide-fuzz-engine --help`); these start
//! it with the folders and defaults of this workspace.

pub mod smoke;
pub mod wrapper;

use anyhow::{Context, Result, bail};
use clap::{Args, Subcommand};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The engine's package, which is also its binary's name.
pub const ENGINE: &str = "opentide-fuzz-engine";

/// The variable that names a built engine for every command here to start, in place of building
/// one: the nightly builds it once and hands it to its shards.
pub const ENGINE_VAR: &str = "OPENTIDE_FUZZ_ENGINE";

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
    /// Fuzz one target for the time given, on `--cores` cores
    ///
    /// Builds first. Each core is an engine process with a folder of its own
    /// (`<out>/cores/<n>/`); they share new entries. A process that ends on a crash, a
    /// run past 2 s or memory past 4 GB has its input saved and is started again from the
    /// on-disk corpus, at most 100 times in a run (`--max-restarts`). The run ends when the
    /// time is up, or after `--plateau-minutes` of fuzzing with no new corpus entry on any core.
    ///
    /// Everything goes to `--out` (by default `target/fuzz-out/<target>`): `corpus/` (the
    /// cores' merged, which the next run starts from), `crashes/` (one input for each crash
    /// signature, each with a `<name>.json` that says what failed and where) and the cores'
    /// scratch folders. The target's `seeds/` and `regressions/` start the corpus, and so do
    /// the `--seeds` given.
    ///
    /// Exit status: 0 the time ran out (or the plateau came) and nothing failed, 1 a crash
    /// was kept, 2 the run could not happen or the restarts were used up.
    Run(RunArgs),
    /// Print the name of each target the engine links
    List,
    /// Run saved inputs through the uninstrumented replay (nextest, `<target>_saved`)
    ///
    /// The inputs a target keeps in git (`seeds/`, `regressions/`, the language corpora) and
    /// those of `--dir`, a folder with a folder for each target (what `fuzz run` writes: a
    /// run's `corpus/` is read, its crashes are not). A failure names the file. By default
    /// `target/fuzz-out` is read when it exists.
    Replay(ReplayArgs),
    /// Keep the smallest input for each edge of a corpus
    ///
    /// Runs each input once, gives each edge to the smallest input that covers it and keeps
    /// those. `--dir` is a folder of inputs (by default `<target>/fuzz-out/<target>/corpus`),
    /// minimised in place unless `--out` names another. Prints the inputs and edges before
    /// and after: the edges are counted again on the kept inputs, so none is lost without
    /// the count saying so. An input that kills the process is left out and named.
    Cmin(CminArgs),
    /// Group crash inputs by signature and print one minimised input for each
    ///
    /// The inputs are the files of the folder given and of the folders named `crashes` under
    /// it, at any depth (a run's folder, a downloaded artifact). Each has the signature in
    /// its `<name>.json`, or, with none, the one a run of it finds. Per signature the
    /// smallest input is shrunk while it still fails the same way and written to `--out`.
    Triage(TriageArgs),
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
    /// Engine processes, each with its own folder and seed; they share new entries
    #[arg(long, default_value_t = 1)]
    pub cores: usize,
    /// The engine's random seed, for a reproducible run
    #[arg(long)]
    pub seed: Option<u64>,
    /// Where the corpus and the crashes go
    #[arg(long, value_name = "DIR")]
    pub out: Option<PathBuf>,
    /// Stop after this many minutes with no new corpus entry on any core
    #[arg(long, value_name = "MINUTES")]
    pub plateau_minutes: Option<f64>,
    /// The most times an engine process is started again after a crash, all cores together
    #[arg(long, default_value_t = 100)]
    pub max_restarts: u32,
    /// The resident-set cap of an engine process, in megabytes (0: none)
    #[arg(long, default_value_t = 4096)]
    pub rss_limit_mb: u64,
    /// Observe every counter in every round (by default the ones no input touches are left out
    /// of the observer, and looked at again every 100,000 inputs)
    #[arg(long)]
    pub no_prune: bool,
    /// Files and folders that start the corpus, besides the target's seeds and regressions
    #[arg(long = "seeds", value_name = "PATH")]
    pub seeds: Vec<PathBuf>,
}

/// `cargo xtask fuzz replay`'s arguments.
#[derive(Debug, Args)]
pub struct ReplayArgs {
    /// The target to replay
    #[arg(required_unless_present = "all", conflicts_with = "all")]
    pub target: Option<String>,
    /// Replay every target
    #[arg(long)]
    pub all: bool,
    /// A folder with a folder for each target (default: `target/fuzz-out`, when it exists)
    #[arg(long, value_name = "DIR")]
    pub dir: Option<PathBuf>,
}

/// `cargo xtask fuzz cmin`'s arguments.
#[derive(Debug, Args)]
pub struct CminArgs {
    /// The target
    pub target: String,
    /// A folder of inputs (default: `target/fuzz-out/<target>/corpus`)
    #[arg(long, value_name = "DIR")]
    pub dir: Option<PathBuf>,
    /// Where the kept inputs go (default: minimise `--dir` in place)
    #[arg(long, value_name = "DIR")]
    pub out: Option<PathBuf>,
}

/// `cargo xtask fuzz triage`'s arguments.
#[derive(Debug, Args)]
pub struct TriageArgs {
    /// The folder of crashes (see the command's help for what is read)
    pub dir: PathBuf,
    /// The target of an input with no signature file
    #[arg(long)]
    pub target: Option<String>,
    /// Where the minimised inputs go (default: `target/fuzz-triage`)
    #[arg(long, value_name = "DIR")]
    pub out: Option<PathBuf>,
    /// Print the crashes as JSON, for a tool
    #[arg(long)]
    pub json: bool,
    /// The most runs to minimise one crash
    #[arg(long, default_value_t = 2000)]
    pub max_probes: usize,
    /// The most seconds to minimise one crash
    #[arg(long, default_value_t = 60)]
    pub seconds: u64,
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
        Cmd::Replay(args) => replay(args),
        Cmd::Cmin(args) => cmin(args),
        Cmd::Triage(args) => triage(args),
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

/// The engine [`ENGINE_VAR`] names, `None` when it names none.
fn given_engine(value: Option<std::ffi::OsString>) -> Result<Option<PathBuf>> {
    let Some(engine) = value.filter(|value| !value.is_empty()).map(PathBuf::from) else {
        return Ok(None);
    };
    if !engine.is_file() {
        bail!("{ENGINE_VAR} names {}, which is no file", engine.display());
    }
    Ok(Some(engine))
}

/// Builds the engine, and returns the binary's path; or the one [`ENGINE_VAR`] names.
///
/// # Errors
/// When cargo fails or cannot run, or the variable names no file.
pub fn build() -> Result<PathBuf> {
    if let Some(engine) = given_engine(std::env::var_os(ENGINE_VAR))? {
        return Ok(engine);
    }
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
        .arg("list")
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
        // `<name>.json` beside `<name>` is the signature of that input, not an input.
        let sidecar = path
            .extension()
            .is_some_and(|extension| extension == "json")
            && path.with_extension("").is_file();
        if path.is_file() && !hidden && !sidecar {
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

/// Runs one engine process (`worker`) on `target` for `seconds`, with its output on this one's.
/// It ends on its first crash: `smoke` wants that. `fuzz run` goes through the supervisor.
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
    run_engine_with(binary, target, seconds, seed, out, seed_files, &[])
}

/// [`run_engine`] with more arguments for the worker (`--no-cmplog`).
///
/// # Errors
/// When the engine cannot be started or the crash folder cannot be read.
pub fn run_engine_with(
    binary: &Path,
    target: &str,
    seconds: u64,
    seed: Option<u64>,
    out: &Path,
    seed_files: &[PathBuf],
    extra: &[&str],
) -> Result<Outcome> {
    let mut command = Command::new(binary);
    command
        .arg("worker")
        .arg(target)
        .args(["--seconds", &seconds.to_string()])
        .arg("--out")
        .arg(out);
    if let Some(seed) = seed {
        command.args(["--seed", &seed.to_string()]);
    }
    command.args(extra);
    command.args(seed_files);
    let status = command.status().context("run the engine")?;
    Ok(Outcome {
        code: status.code(),
        crashes: crashes(out)?,
    })
}

/// Raw object files of `crates/testdata` that also start a target's corpus, each with the byte
/// the target reads first (`tide`'s mode byte: `0` is a raw file). The old shell wrapper passed
/// these folders; the replay does not read them.
const RAW_SEED_FOLDERS: &[(&str, &str, &[u8])] = &[
    ("tide", "crates/testdata/objects", &[0]),
    (
        "tide",
        "crates/testdata/workspaces/tide_corpus/objects",
        &[0],
    ),
];

/// What starts a target's corpus: every input the replay reads for it (`saved::inputs`: the
/// language corpora of `crates/testdata`, `seeds/` and `regressions/`, each as the target reads
/// it: the metadata line of a corpus file dropped, line ends normalised, the setting prefixed),
/// then [`RAW_SEED_FOLDERS`]. Named by index, so two files of one name stay apart.
fn seed_inputs(root: &Path, target: &str) -> Vec<(String, Vec<u8>)> {
    let mut found: Vec<(String, Vec<u8>)> =
        opentide_fuzz::saved::inputs(target, None, &opentide_fuzz::saved::known())
            .into_iter()
            .map(|input| {
                let name = input
                    .path
                    .file_name()
                    .map_or_else(String::new, |name| name.to_string_lossy().into_owned());
                (name, input.bytes)
            })
            .collect();
    for (_, folder, prefix) in RAW_SEED_FOLDERS.iter().filter(|(name, ..)| *name == target) {
        for path in opentide_fuzz::saved::files(&root.join(folder)) {
            if let Ok(bytes) = std::fs::read(&path) {
                let text = opentide_fuzz::saved::with_lf_line_ends(&bytes);
                let name = path
                    .file_name()
                    .map_or_else(String::new, |name| name.to_string_lossy().into_owned());
                found.push((name, [*prefix, &text].concat()));
            }
        }
    }
    found
}

/// The folder of a target's starting corpus, written fresh under `scratch`; none when the target
/// has no saved input.
fn saved_seeds(root: &Path, scratch: &Path, target: &str) -> Result<Option<PathBuf>> {
    let inputs = seed_inputs(root, target);
    if inputs.is_empty() {
        return Ok(None);
    }
    let dir = scratch.join("fuzz-seeds").join(target);
    if dir.exists() {
        std::fs::remove_dir_all(&dir).with_context(|| dir.display().to_string())?;
    }
    std::fs::create_dir_all(&dir).with_context(|| dir.display().to_string())?;
    for (index, (name, bytes)) in inputs.iter().enumerate() {
        let path = dir.join(format!("{index:05}-{name}"));
        std::fs::write(&path, bytes).with_context(|| path.display().to_string())?;
    }
    Ok(Some(dir))
}

/// The engine's `run` arguments for `args`, `out` and the seed folders.
fn run_arguments(args: &RunArgs, out: &Path, seeds: &[PathBuf]) -> Vec<std::ffi::OsString> {
    let mut command: Vec<std::ffi::OsString> = vec![
        "run".into(),
        (&args.target).into(),
        "--seconds".into(),
        seconds(args.minutes).to_string().into(),
        "--cores".into(),
        args.cores.to_string().into(),
        "--max-restarts".into(),
        args.max_restarts.to_string().into(),
        "--rss-limit-mb".into(),
        args.rss_limit_mb.to_string().into(),
        "--out".into(),
        out.into(),
    ];
    if let Some(seed) = args.seed {
        command.extend(["--seed".into(), seed.to_string().into()]);
    }
    if let Some(plateau) = args.plateau_minutes {
        command.extend([
            "--plateau-seconds".into(),
            seconds(plateau).to_string().into(),
        ]);
    }
    if args.no_prune {
        command.push("--no-prune".into());
    }
    command.push("--".into());
    command.extend(seeds.iter().map(Into::into));
    command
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
    let mut seeds: Vec<PathBuf> =
        saved_seeds(&workspace.root, &workspace.target_directory, &args.target)?
            .into_iter()
            .collect();
    seeds.extend(args.seeds.iter().cloned());
    let status = Command::new(&binary)
        .args(run_arguments(args, &out, &seeds))
        .status()
        .context("run the engine")?;
    let found = crashes(&out)?;
    for file in &found {
        eprintln!("fuzz: the target failed on {}", file.display());
    }
    let exit = run_exit(status.code(), found.len());
    if exit == 2 {
        eprintln!("fuzz: the run did not complete ({status})");
    }
    Ok(exit)
}

/// The folder `fuzz run` writes by default.
fn default_out(workspace: &Workspace) -> PathBuf {
    workspace.target_directory.join("fuzz-out")
}

fn replay(args: &ReplayArgs) -> Result<u8> {
    let workspace = workspace()?;
    let dir = args
        .dir
        .clone()
        .or_else(|| Some(default_out(&workspace)).filter(|out| out.is_dir()));
    let mut command = Command::new(cargo());
    command
        .current_dir(&workspace.root)
        .args(["nextest", "run", "--locked", "-p", "opentide-fuzz"])
        .args(["-E", "test(/_saved$/)", "--no-fail-fast"]);
    if let Some(target) = &args.target {
        command.env(TARGET_VARIABLE, target);
    }
    if let Some(dir) = dir {
        let dir = std::path::absolute(&dir).with_context(|| dir.display().to_string())?;
        eprintln!("fuzz: replaying the saved inputs and {}", dir.display());
        command.env("OPENTIDE_FUZZ_CORPUS", dir);
    }
    let status = command.status().context("run cargo nextest")?;
    Ok(u8::from(!status.success()))
}

/// The variable that limits the replay to one target (`opentide_fuzz::saved::TARGET_VARIABLE`).
const TARGET_VARIABLE: &str = "OPENTIDE_FUZZ_TARGET";

fn cmin(args: &CminArgs) -> Result<u8> {
    let workspace = workspace()?;
    let binary = build()?;
    let dir = args
        .dir
        .clone()
        .unwrap_or_else(|| default_out(&workspace).join(&args.target).join("corpus"));
    let mut command = Command::new(binary);
    command.args(["cmin", &args.target, "--dir"]).arg(&dir);
    if let Some(out) = &args.out {
        command.arg("--out").arg(out);
    }
    let status = command.status().context("run the engine")?;
    Ok(u8::from(!status.success()) * 2)
}

fn triage(args: &TriageArgs) -> Result<u8> {
    let workspace = workspace()?;
    let binary = build()?;
    let out = args
        .out
        .clone()
        .unwrap_or_else(|| workspace.target_directory.join("fuzz-triage"));
    let mut command = Command::new(binary);
    command
        .arg("triage")
        .arg(&args.dir)
        .arg("--out")
        .arg(&out)
        .args(["--max-probes", &args.max_probes.to_string()])
        .args(["--seconds", &args.seconds.to_string()]);
    if let Some(target) = &args.target {
        command.args(["--target", target]);
    }
    if args.json {
        command.arg("--json");
    }
    let status = command.status().context("run the engine")?;
    Ok(u8::from(!status.success()) * 2)
}

/// The exit code of `fuzz run` from the engine's status and the crashes kept.
#[must_use]
pub fn run_exit(code: Option<i32>, kept: usize) -> u8 {
    match code {
        Some(0 | 1) if kept > 0 => 1,
        Some(0) => 0,
        _ => 2,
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
    fn a_given_engine_is_started_and_a_missing_one_is_an_error() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let engine = dir.path().join(ENGINE);
        assert_eq!(given_engine(None)?, None);
        assert_eq!(given_engine(Some("".into()))?, None);
        assert!(given_engine(Some(engine.clone().into())).is_err());
        std::fs::write(&engine, "")?;
        assert_eq!(given_engine(Some(engine.clone().into()))?, Some(engine));
        Ok(())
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
        // Only `<name>.json` beside `<name>` is a signature; other extensions are inputs.
        std::fs::write(out.path().join("crashes/a.json"), b"{}")?;
        std::fs::write(out.path().join("crashes/b.txt"), b"x")?;
        std::fs::write(out.path().join("crashes/lone.json"), b"{}")?;
        std::fs::create_dir(out.path().join("crashes/dir"))?;
        let names: Vec<_> = crashes(out.path())?
            .iter()
            .filter_map(|path| path.file_name()?.to_str().map(str::to_string))
            .collect();
        assert_eq!(names, ["a", "b", "b.txt", "lone.json"]);
        Ok(())
    }

    #[test]
    fn a_run_exits_with_1_for_a_kept_crash_and_2_when_it_did_not_complete() {
        assert_eq!(run_exit(Some(0), 0), 0);
        assert_eq!(run_exit(Some(0), 2), 1, "a crash kept, the time ran out");
        assert_eq!(run_exit(Some(1), 1), 1);
        assert_eq!(
            run_exit(Some(1), 0),
            2,
            "a crash status with nothing kept is no finding"
        );
        assert_eq!(
            run_exit(Some(2), 1),
            2,
            "the restarts were used up, or the run failed"
        );
        assert_eq!(run_exit(None, 1), 2, "killed");
    }

    #[test]
    fn the_engine_is_given_the_runs_arguments_and_seeds() {
        let Cmd::Run(args) = crate::parse_subcommand::<Cmd>(&[
            "run",
            "kql",
            "--minutes",
            "3",
            "--cores",
            "2",
            "--seed",
            "9",
            "--plateau-minutes",
            "0.5",
            "--max-restarts",
            "7",
            "--rss-limit-mb",
            "512",
            "--seeds",
            "extra",
        ])
        .expect("run") else {
            panic!("not run")
        };
        let arguments: Vec<String> = run_arguments(
            &args,
            Path::new("o"),
            &[PathBuf::from("s1"), PathBuf::from("s2")],
        )
        .iter()
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
        assert_eq!(
            arguments,
            [
                "run",
                "kql",
                "--seconds",
                "180",
                "--cores",
                "2",
                "--max-restarts",
                "7",
                "--rss-limit-mb",
                "512",
                "--out",
                "o",
                "--seed",
                "9",
                "--plateau-seconds",
                "30",
                "--",
                "s1",
                "s2"
            ]
        );
        assert_eq!(args.seeds, [PathBuf::from("extra")]);
    }

    #[test]
    fn a_targets_seeds_are_what_the_replay_reads_and_the_raw_folders() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let kql = seed_inputs(&root, "kql");
        let replay = opentide_fuzz::saved::inputs("kql", None, &opentide_fuzz::saved::known());
        assert_eq!(kql.len(), replay.len());
        assert!(
            kql.len() > 100,
            "the language corpus seeds kql: {}",
            kql.len()
        );
        // Every saved directory of the target that holds a file contributes one.
        for directory in opentide_fuzz::saved::directories("kql", None) {
            let files = opentide_fuzz::saved::files(&directory.path);
            let Some(first) = files.first().and_then(|path| path.file_name()) else {
                continue;
            };
            let first = first.to_string_lossy();
            assert!(
                kql.iter().any(|(name, _)| *name == *first),
                "{}: no seed from it",
                directory.path.display()
            );
        }
        // The corpus files' metadata line is gone, the setting is in front.
        let prefix = opentide_fuzz::targets::lang::corpus_prefix("kql");
        assert!(kql.iter().any(|(_, bytes)| bytes.starts_with(prefix)));
        // Tide's raw object files come with the mode byte `0` in front.
        let tide = seed_inputs(&root, "tide");
        assert!(tide.len() > replay_count("tide"), "raw folders add seeds");
        assert!(
            tide.iter()
                .any(|(name, bytes)| name == "rule-1.0.yaml" && bytes.first() == Some(&0))
        );
    }

    fn replay_count(target: &str) -> usize {
        opentide_fuzz::saved::inputs(target, None, &opentide_fuzz::saved::known()).len()
    }

    #[test]
    fn the_seed_folder_is_written_fresh_and_a_target_without_seeds_has_none() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let scratch = tempfile::tempdir().expect("a temporary directory");
        let dir = saved_seeds(&root, scratch.path(), "kql")
            .expect("write the seeds")
            .expect("kql has seeds");
        let count = opentide_fuzz::saved::files(&dir).len();
        assert_eq!(count, seed_inputs(&root, "kql").len());
        // A second run replaces the folder, it does not add to it.
        saved_seeds(&root, scratch.path(), "kql").expect("write again");
        assert_eq!(opentide_fuzz::saved::files(&dir).len(), count);
        assert_eq!(
            saved_seeds(&root, scratch.path(), "no_such_target").expect("no seeds"),
            None
        );
    }

    #[test]
    fn the_new_commands_parse() {
        assert!(matches!(
            crate::parse_subcommand::<Cmd>(&["replay", "kql"]),
            Ok(Cmd::Replay(args)) if args.target.as_deref() == Some("kql") && !args.all
        ));
        assert!(matches!(
            crate::parse_subcommand::<Cmd>(&["replay", "--all", "--dir", "d"]),
            Ok(Cmd::Replay(args)) if args.all && args.dir.is_some()
        ));
        assert!(
            crate::parse_subcommand::<Cmd>(&["replay"]).is_err(),
            "a target or --all"
        );
        assert!(crate::parse_subcommand::<Cmd>(&["replay", "kql", "--all"]).is_err());
        assert!(matches!(
            crate::parse_subcommand::<Cmd>(&["cmin", "kql", "--dir", "d", "--out", "o"]),
            Ok(Cmd::Cmin(args)) if args.out.is_some()
        ));
        assert!(matches!(
            crate::parse_subcommand::<Cmd>(&["triage", "crashes", "--target", "kql", "--json"]),
            Ok(Cmd::Triage(args)) if args.json && args.target.as_deref() == Some("kql")
        ));
        assert!(crate::parse_subcommand::<Cmd>(&["triage"]).is_err());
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
    #[test]
    fn an_instrument_directory_is_named_for_the_crates_in_it() {
        let base = Path::new("/t");
        let names = |list: &[&str]| list.iter().map(ToString::to_string).collect::<Vec<_>>();
        let directory = |list: &[&str]| {
            target_directory_for(base, Some(names(list).as_slice()))
                .strip_prefix("/t/fuzz-instrument")
                .unwrap()
                .to_string_lossy()
                .into_owned()
        };
        // Letters, digits and underscores stay, a comma becomes `+`, anything else goes.
        let label = |list: &[&str]| directory(list).rsplit_once('-').unwrap().0.to_owned();
        assert_eq!(label(&["a_1", "b"]), "a_1+b");
        assert_eq!(label(&["a-b.c", "d e"]), "abc+de");
        assert_eq!(label(&["Z9"]), "Z9");
        assert_eq!(label(&[]), "none");
        // The label is cut at forty characters; the hash is twelve hex digits.
        let long = "x".repeat(60);
        assert_eq!(label(&[long.as_str()]), "x".repeat(40));
        let hash = directory(&["a_1", "b"])
            .rsplit_once('-')
            .unwrap()
            .1
            .to_owned();
        assert_eq!(hash.len(), 12);
        assert!(hash.chars().all(|c| c.is_ascii_hexdigit()), "{hash}");
    }
}
