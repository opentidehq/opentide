//! The `corpus` subcommands: argument parsing, files and processes.

use super::coverage;
use super::faults::{self, Catalogue, Finding, Kind, Verdict};
use super::generate::{self, Counts, Layout, Options};
use super::workspace::Workspace;
use anyhow::{Context, Result, bail};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Instant;

/// `cargo xtask corpus <command>`: the corpora of UC-0.6 (#804).
///
/// `faults --check` and `clean` run this checkout's command line in process.
#[derive(clap::Subcommand, Debug)]
pub enum Cmd {
    /// Write the heavy workspace for a seed (default counts 300/300/500,
    /// --scale multiplies them); DIR must not exist or be empty
    Generate(GenerateArgs),
    /// Apply each fault kind of tests/corpora/faults.toml to its own copy of the
    /// clean workspace and check what this checkout's command line reports for
    /// it, or write one workspace with every kind applied (--out)
    Faults(FaultsArgs),
    /// Run validate and lint on a workspace that must have no error and no warning
    Clean(CleanArgs),
    /// Report which of the codes in tests/corpora/codes.toml the fault catalogue
    /// covers
    Coverage(CoverageArgs),
}

/// The arguments of `corpus generate`.
#[derive(clap::Args, Debug)]
pub struct GenerateArgs {
    /// The seed
    #[arg(long)]
    seed: u64,
    /// Multiply the default counts by this factor, in (0, 1000]
    #[arg(long, value_name = "F", value_parser = parse_scale)]
    scale: Option<Counts>,
    /// The threats
    #[arg(long, value_name = "N", conflicts_with = "scale")]
    threats: Option<usize>,
    /// The objectives
    #[arg(long, value_name = "N", conflicts_with = "scale")]
    objectives: Option<usize>,
    /// The rules
    #[arg(long, value_name = "N", conflicts_with = "scale")]
    rules: Option<usize>,
    /// How the files are laid out: standard, explicit or custom
    #[arg(long, value_parser = parse_layout, default_value = "explicit")]
    layout: Layout,
    /// Write the workspace to DIR (required, or --digest)
    #[arg(long, value_name = "DIR")]
    out: Option<String>,
    /// Print the digest instead of writing
    #[arg(long)]
    digest: bool,
}

/// `--scale` as clap reads it.
fn parse_scale(text: &str) -> Result<Counts, String> {
    let factor: f64 = text
        .parse()
        .map_err(|_| format!("`{text}` is not a number"))?;
    Counts::scaled(factor).ok_or_else(|| format!("`{text}` is not in (0, 1000]"))
}

/// `--layout` as clap reads it.
fn parse_layout(text: &str) -> Result<Layout, String> {
    Layout::parse(text).ok_or_else(|| format!("`{text}` is not standard, explicit or custom"))
}

impl GenerateArgs {
    /// The generator's options, the directory to write to and whether to print
    /// the digest instead.
    fn options(&self) -> (Options, Option<String>, bool) {
        let base = self.scale.unwrap_or(generate::DEFAULT_COUNTS);
        let counts = Counts {
            threats: self.threats.unwrap_or(base.threats),
            objectives: self.objectives.unwrap_or(base.objectives),
            rules: self.rules.unwrap_or(base.rules),
        };
        (
            Options {
                platforms: crate::corpus::vocab::PLATFORMS,
                tidy: true,
                seed: self.seed,
                counts,
                layout: self.layout,
            },
            self.out.clone(),
            self.digest,
        )
    }
}

/// The arguments of `corpus faults`.
#[derive(clap::Args, Debug)]
pub struct FaultsArgs {
    /// Check the command line reports exactly the expected codes and severities
    /// for each kind
    #[arg(long)]
    check: bool,
    /// Only these fault kinds
    #[arg(long, value_name = "ID", value_delimiter = ',')]
    only: Option<Vec<String>>,
    /// Run this many kinds at once (default: the available parallelism)
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(usize))]
    jobs: Option<usize>,
    /// Keep the workspaces in DIR, which must not exist
    #[arg(long, value_name = "DIR")]
    keep: Option<PathBuf>,
    /// Write the verdicts as JSON to FILE
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Write one workspace ([combined] counts) with every fault kind not marked
    /// isolated applied once (twice if cross-file)
    #[arg(long, value_name = "DIR")]
    out: Option<PathBuf>,
    /// The catalogue (default: tests/corpora/faults.toml)
    #[arg(long, value_name = "FILE")]
    catalogue: Option<PathBuf>,
}

/// The arguments of `corpus coverage`.
#[derive(clap::Args, Debug)]
pub struct CoverageArgs {
    /// Fail when COVERAGE.md is stale
    #[arg(long, conflicts_with = "write")]
    check: bool,
    /// Write COVERAGE.md
    #[arg(long)]
    write: bool,
    /// The corpora directory (default: tests/corpora)
    #[arg(long, value_name = "DIR")]
    dir: Option<PathBuf>,
}

/// The arguments of `corpus clean`.
#[derive(clap::Args, Debug)]
pub struct CleanArgs {
    /// The workspace to run on
    #[arg(long, value_name = "DIR")]
    repo: Option<PathBuf>,
}

/// Runs `corpus <args>` (the arguments after `corpus`, as a fixture's `argv`
/// names them); the process exit status.
pub fn run(args: &[String]) -> Result<u8> {
    use clap::Parser;
    #[derive(Parser)]
    #[command(name = "corpus", bin_name = "cargo xtask corpus")]
    struct Cli {
        #[command(subcommand)]
        command: Cmd,
    }
    match Cli::try_parse_from(std::iter::once(&"corpus".to_owned()).chain(args)) {
        Ok(cli) => run_command(&cli.command),
        // Help is printed and succeeds; a usage error is the caller's to report.
        Err(error) if !error.use_stderr() => {
            error.print()?;
            Ok(0)
        }
        Err(error) => Err(error.into()),
    }
}

/// Runs a parsed `corpus` command; the process exit status.
pub fn run_command(command: &Cmd) -> Result<u8> {
    match command {
        Cmd::Generate(args) => generate_command(args),
        Cmd::Faults(args) => faults_command(args),
        Cmd::Clean(args) => clean_command(args),
        Cmd::Coverage(args) => coverage_command(args),
    }
}

fn generate_command(args: &GenerateArgs) -> Result<u8> {
    let (options, out, digest) = args.options();
    let started = Instant::now();
    let workspace = generate::generate(&options);
    if digest {
        println!("{}", workspace.digest());
        return Ok(0);
    }
    let out = out.context("--out is required (or --digest)")?;
    write_workspace(&workspace, Path::new(&out))?;
    eprintln!(
        "corpus generate: seed {} ({}) into {out} in {} ms; digest {}",
        options.seed,
        workspace.summary(),
        started.elapsed().as_millis(),
        workspace.digest()
    );
    Ok(0)
}

/// Writes `workspace` under `root`, which must not exist or be empty: the
/// generator never overwrites a file it did not write.
pub fn write_workspace(workspace: &Workspace, root: &Path) -> Result<()> {
    if root.exists() {
        let mut entries =
            std::fs::read_dir(root).with_context(|| format!("cannot read {}", root.display()))?;
        if entries.next().is_some() {
            bail!("{} exists and is not empty", root.display());
        }
    }
    for (path, text) in workspace.rendered() {
        if !super::faults::is_relative_inside(&path) {
            bail!("{path} is not a path inside the workspace");
        }
        let target = root.join(&path);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent)
                .with_context(|| format!("cannot create {}", parent.display()))?;
        }
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&target)
            .with_context(|| format!("cannot create {}", target.display()))?;
        std::io::Write::write_all(&mut file, text.as_bytes())
            .with_context(|| format!("cannot write {}", target.display()))?;
    }
    Ok(())
}

/// The repository root: `CARGO_MANIFEST_DIR`'s parent as `cargo run` sets
/// it at run time, else the working directory (never compiled in:
/// xtask/AGENTS.md).
pub fn repo_root() -> PathBuf {
    std::env::var_os("CARGO_MANIFEST_DIR")
        .map(PathBuf::from)
        .and_then(|dir| dir.parent().map(Path::to_path_buf))
        .unwrap_or_else(|| PathBuf::from("."))
}

/// `tests/corpora/` under the repository root.
pub fn corpora_dir() -> PathBuf {
    repo_root().join("tests").join("corpora")
}

/// The variables that would point a run at another workspace, or change what it
/// prints.
const POINTERS: [&str; 5] = [
    "OPENTIDE_REPO_ROOT",
    "OPENTIDE_TIDE_WORKSPACE",
    "OPENTIDE_DATA_ROOT",
    "OPENTIDE_DEBUG",
    "OPENTIDE_PROXY",
];

/// A run's environment: the inherited variables without [`POINTERS`], no
/// colour, and the kind's own variables over both. A kind that sets a proxy
/// gets only its own: an inherited spelling of another proxy variable would
/// let the run reach the network.
fn run_env(
    inherited: impl IntoIterator<Item = (String, String)>,
    own: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let is_proxy = |name: &str| name.to_ascii_lowercase().ends_with("_proxy");
    let own_proxy = own.keys().any(|name| is_proxy(name));
    let dropped = |name: &str| POINTERS.contains(&name) || (own_proxy && is_proxy(name));
    let mut env: BTreeMap<String, String> = inherited
        .into_iter()
        .filter(|(name, _)| !dropped(name))
        .collect();
    env.insert("NO_COLOR".to_owned(), "1".to_owned());
    env.extend(own.clone());
    env
}

/// How many objects (validate) or object files (lint) the run checked.
fn checked(document: &serde_json::Value) -> Option<u64> {
    let summary = document.get("summary")?;
    summary
        .get("objects")
        .or_else(|| summary.get("files"))
        .and_then(serde_json::Value::as_u64)
}

/// A run that checked nothing, or stopped, proves nothing: `failure` must
/// be null and the run must have checked `expected` objects (at least one,
/// when `None`).
fn require_checked(
    document: &serde_json::Value,
    expected: Option<usize>,
    what: &str,
) -> Result<()> {
    if let Some(failure) = document.get("failure").filter(|f| !f.is_null()) {
        bail!("{what}: the run failed: {failure}");
    }
    let count = checked(document).unwrap_or(0);
    let count = usize::try_from(count).unwrap_or(usize::MAX);
    match expected {
        Some(expected) if count != expected => {
            bail!("{what}: the run checked {count} objects, not {expected}")
        }
        None if count == 0 => bail!("{what}: the run checked no object"),
        _ => Ok(()),
    }
}

/// `require_checked` for a run of `command`: a whole `validate` or `lint`
/// must have checked every object; a run of one check (`--check cve`,
/// `--check sharing-config`), which loads no object, must not have failed.
fn require_run(
    document: &serde_json::Value,
    command: &[String],
    objects: usize,
    what: &str,
) -> Result<()> {
    if command.len() == 1 {
        return require_checked(document, Some(objects), what);
    }
    match document.get("failure").filter(|f| !f.is_null()) {
        Some(failure) => bail!("{what}: the run failed: {failure}"),
        None => Ok(()),
    }
}

/// The number of object files (threats, objectives, rules) in `workspace`.
fn object_files(workspace: &Workspace) -> usize {
    use super::workspace::Family;
    workspace
        .files
        .iter()
        .filter(|f| matches!(f.family, Family::Threat | Family::Objective | Family::Rule))
        .count()
}

/// A command's working directory: a fresh temporary directory removed when
/// this is dropped, however the run ends, or the directory `--keep` names,
/// which stays.
pub(crate) struct Scratch {
    /// The directory, absolute.
    pub(crate) path: PathBuf,
    /// The temporary directory `path` is, removed on drop; `None` for `--keep`.
    _temp: Option<tempfile::TempDir>,
}

impl Scratch {
    /// A new directory named `prefix` and a unique suffix under the system's
    /// temporary directory, or `keep`, which must not exist yet (a kept run
    /// never writes over another).
    pub(crate) fn new(prefix: &str, keep: Option<&Path>) -> Result<Scratch> {
        let Some(dir) = keep else {
            let temp = tempfile::Builder::new()
                .prefix(prefix)
                .tempdir()
                .context("cannot create a temporary directory")?;
            return Ok(Scratch {
                path: temp.path().to_path_buf(),
                _temp: Some(temp),
            });
        };
        // Absolute, so that a path handed to a run (XDG_STATE_HOME) is one it
        // honours.
        let path = std::path::absolute(dir)
            .with_context(|| format!("cannot resolve {}", dir.display()))?;
        if path.exists() {
            bail!(
                "{} exists; remove it or name another --keep",
                path.display()
            );
        }
        std::fs::create_dir_all(&path)
            .with_context(|| format!("cannot create {}", path.display()))?;
        Ok(Scratch { path, _temp: None })
    }
}

/// A `faults` command line, resolved.
struct FaultArgs {
    check: bool,
    only: Option<BTreeSet<String>>,
    jobs: usize,
    keep: Option<PathBuf>,
    report: Option<PathBuf>,
    out: Option<PathBuf>,
    catalogue: PathBuf,
}

impl FaultsArgs {
    /// The arguments with their defaults.
    fn resolve(&self) -> FaultArgs {
        FaultArgs {
            check: self.check,
            only: self.only.as_ref().map(|ids| ids.iter().cloned().collect()),
            jobs: self
                .jobs
                .unwrap_or_else(|| std::thread::available_parallelism().map_or(2, |n| n.get()))
                .max(1),
            keep: self.keep.clone(),
            report: self.report.clone(),
            out: self.out.clone(),
            catalogue: self
                .catalogue
                .clone()
                .unwrap_or_else(|| corpora_dir().join("faults.toml")),
        }
    }
}

pub(crate) fn load_catalogue(path: &Path) -> Result<Catalogue> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("cannot read {}", path.display()))?;
    Catalogue::parse(&text).with_context(|| format!("in {}", path.display()))
}

/// Runs this checkout's `opentide --json --repo ROOT ARGS...` in process, in
/// [`run_env`]'s environment, and parses its document.
fn run_opentide(
    root: &Path,
    args: &[String],
    env: &BTreeMap<String, String>,
) -> Result<serde_json::Value> {
    let env = opentide_cli::env::Env::from_pairs(run_env(std::env::vars(), env));
    let command_line: Vec<String> = ["--json".to_owned(), "--repo".to_owned()]
        .into_iter()
        .chain([root.to_string_lossy().into_owned()])
        .chain(args.iter().cloned())
        .collect();
    let captured = opentide_cli::embed::run_captured(
        &command_line,
        &env,
        root,
        env!("CARGO_PKG_VERSION"),
        false,
    );
    serde_json::from_slice(&captured.stdout).with_context(|| {
        format!(
            "no JSON document for {args:?} in {}; stderr: {}",
            root.display(),
            String::from_utf8_lossy(&captured.stderr)
        )
    })
}

fn faults_command(args: &FaultsArgs) -> Result<u8> {
    let parsed = args.resolve();
    let catalogue = load_catalogue(&parsed.catalogue)?;
    if let Some(out) = &parsed.out {
        return materialise(&catalogue, out);
    }
    if !parsed.check {
        bail!("faults needs --check or --out");
    }
    let base = generate::generate(&catalogue.base.options()?);
    let kinds: Vec<&Kind> = catalogue
        .kinds
        .iter()
        .filter(|k| parsed.only.as_ref().is_none_or(|only| only.contains(&k.id)))
        .collect();
    if let Some(only) = &parsed.only {
        for id in only {
            if catalogue.kind(id).is_none() {
                bail!("--only: no fault kind `{id}`");
            }
        }
    }
    let guard = Scratch::new("opentide-corpus-faults-", parsed.keep.as_deref())?;
    let scratch = guard.path.clone();
    let started = Instant::now();
    // The clean base must be clean under every command the kinds use.
    let commands: BTreeSet<Run> = kinds
        .iter()
        .filter(|k| k.baseline)
        .map(|k| (k.command.clone(), k.env.clone()))
        .collect();
    let base_dir = scratch.join("_base");
    write_workspace(&base, &base_dir)?;
    let notes = check_clean_base(&base, &base_dir, &scratch, &commands)?;
    let mut verdicts: Vec<(Verdict, Vec<String>)> = Vec::new();
    let mut errors: Vec<String> = Vec::new();
    for outcome in crate::parallel::in_order_on(parsed.jobs, &kinds, |kind| {
        run_kind(&base, &notes, kind, &scratch)
            .map(|(verdict, targets)| (catalogue.settle(verdict), targets))
            .map_err(|error| format!("{}: {error:#}", kind.id))
    }) {
        match outcome {
            Ok(result) => verdicts.push(result),
            Err(error) => errors.push(error),
        }
    }
    verdicts.sort_by(|a, b| a.0.id.cmp(&b.0.id));
    drop(guard);
    if verdicts.len() + errors.len() != kinds.len() {
        errors.push(format!(
            "{} kinds ran, {} reported: a result was lost",
            kinds.len(),
            verdicts.len() + errors.len()
        ));
    }
    let failed: Vec<&(Verdict, Vec<String>)> = verdicts
        .iter()
        .filter(|(v, _)| !v.problems.is_empty())
        .collect();
    let known = verdicts.iter().filter(|(v, _)| v.known.is_some()).count();
    print_verdicts(&verdicts, &errors);
    if let Some(report) = &parsed.report {
        write_verdicts_report(report, &verdicts)?;
    }
    println!(
        "corpus faults: {} kinds, {} passed, {} failed, {} known to fail, {} could not run, in {:.1} s",
        kinds.len(),
        verdicts.len() - failed.len() - known,
        failed.len(),
        known,
        errors.len(),
        started.elapsed().as_secs_f64()
    );
    if !errors.is_empty() {
        return Ok(2);
    }
    Ok(u8::from(!failed.is_empty()))
}

/// A kind's command and its own environment variables.
type Run = (Vec<String>, BTreeMap<String, String>);

/// The clean base must be clean under every command the kinds use: no error and
/// no warning. The notes (`info`) lint gives on it are returned per command: a
/// kind's run has them too, whatever it renames, and they are not the kind's.
fn check_clean_base(
    base: &Workspace,
    base_dir: &Path,
    scratch: &Path,
    commands: &BTreeSet<Run>,
) -> Result<BTreeMap<Run, Vec<Finding>>> {
    let mut notes = BTreeMap::new();
    for run in commands {
        let (command, mut env) = run.clone();
        env.entry("XDG_STATE_HOME".to_string())
            .or_insert_with(|| scratch.join("_state").to_string_lossy().into_owned());
        let document = run_opentide(base_dir, &command, &env)?;
        require_run(
            &document,
            &command,
            object_files(base),
            &format!("the clean base under {command:?}"),
        )?;
        let found = faults::findings(&document, &base_dir.to_string_lossy())?;
        if let Some(first) = found.iter().find(|finding| finding.severity != "info") {
            bail!("the clean base workspace has a finding under {command:?}: {first:?}");
        }
        notes.insert(run.clone(), found);
    }
    Ok(notes)
}

/// Prints one line per verdict (its problems under it) and per error.
fn print_verdicts(verdicts: &[(Verdict, Vec<String>)], errors: &[String]) {
    for (verdict, _) in verdicts {
        let status = match (&verdict.known, verdict.problems.is_empty()) {
            (Some(_), _) => "known",
            (None, true) => "ok",
            (None, false) => "FAIL",
        };
        let reported: Vec<String> = verdict
            .reported
            .iter()
            .map(|(code, n)| format!("{code}x{n}"))
            .collect();
        println!("{status:<5} {:<48} {}", verdict.id, reported.join(" "));
        for problem in verdict.known.iter().chain(&verdict.problems) {
            println!("       - {problem}");
        }
    }
    for error in errors {
        println!("ERR   {error}");
    }
}

/// Writes the verdicts as JSON to `report`.
fn write_verdicts_report(report: &Path, verdicts: &[(Verdict, Vec<String>)]) -> Result<()> {
    let json: Vec<serde_json::Value> = verdicts
        .iter()
        .map(|(v, targets)| {
            serde_json::json!({
                "id": v.id,
                "ok": v.problems.is_empty(),
                "problems": v.problems,
                "known_failure": v.known,
                "reported": v.reported,
                "targets": targets,
            })
        })
        .collect();
    std::fs::write(report, serde_json::to_string_pretty(&json)? + "\n")
        .with_context(|| format!("cannot write {}", report.display()))
}

/// Drops from `found` what the clean base reports too: the same code and
/// message, whatever the file's name.
fn drop_notes(found: &mut Vec<Finding>, notes: &[Finding]) {
    let same = |a: &Finding, b: &Finding| a.code == b.code && a.message == b.message;
    found.retain(|finding| !notes.iter().any(|note| same(note, finding)));
}

/// Two rules run the same query.
const QUERY_COPIED: &str = "query_copied";

fn run_kind(
    base: &Workspace,
    notes: &BTreeMap<Run, Vec<Finding>>,
    kind: &Kind,
    scratch: &Path,
) -> Result<(Verdict, Vec<String>)> {
    let mut workspace = base.clone();
    let targets = faults::select(&workspace, kind, &BTreeSet::new())?;
    let target_paths = faults::apply(&mut workspace, kind, &targets)?;
    let dir = scratch.join(&kind.id);
    write_workspace(&workspace, &dir)?;
    // Crash logs of a crashing run stay in the scratch directory.
    let mut env = kind.env.clone();
    env.entry("XDG_STATE_HOME".to_string())
        .or_insert_with(|| scratch.join("_state").to_string_lossy().into_owned());
    let document = run_opentide(&dir, &kind.command, &env)?;
    let mut found = faults::findings(&document, &dir.to_string_lossy())?;
    if let Some(notes) = notes.get(&(kind.command.clone(), kind.env.clone())) {
        drop_notes(&mut found, notes);
    }
    // A kind writes one query into each of its rules, which makes them copies.
    // That is true, and only the kind that asks for it is about it.
    if !kind.codes.iter().any(|code| code == QUERY_COPIED) {
        found.retain(|finding| finding.code != QUERY_COPIED);
    }
    // A silence proves something only if the run checked every object.
    if kind.codes.is_empty() {
        require_run(&document, &kind.command, object_files(&workspace), &kind.id)?;
    }
    Ok((faults::judge(kind, &target_paths, &found), target_paths))
}

/// `DIR.faults.json` beside `DIR` (also for `DIR/`), never inside it.
fn manifest_path(out: &Path) -> Result<PathBuf> {
    let name = out
        .file_name()
        .with_context(|| format!("--out {} names no directory", out.display()))?;
    let mut manifest_name = name.to_os_string();
    manifest_name.push(".faults.json");
    Ok(out.with_file_name(manifest_name))
}

/// Writes the combined fault workspace and its manifest.
pub(crate) fn materialise(catalogue: &Catalogue, out: &Path) -> Result<u8> {
    let options = catalogue.combined_options()?;
    let mut workspace = generate::generate(&options);
    let mut taken = BTreeSet::new();
    let mut manifest = Vec::new();
    for kind in catalogue.kinds.iter().filter(|k| !k.isolated) {
        let mut once = kind.clone();
        once.count = kind.combined_count();
        let kind = &once;
        let targets = faults::select(&workspace, kind, &taken)?;
        taken.extend(targets.iter().copied());
        let before = workspace.files.len();
        faults::apply(&mut workspace, kind, &targets)?;
        if workspace.files.len() < before {
            bail!("fault kind `{}` deletes files; mark it isolated", kind.id);
        }
        // The files the kind changed, and those it added (a state shard, a
        // configuration file), where its findings are.
        let files: Vec<String> = targets
            .iter()
            .copied()
            .chain(before..workspace.files.len())
            .map(|i| workspace.files[i].path.clone())
            .collect();
        // Files a kind adds are its own, never another kind's target.
        taken.extend(before..workspace.files.len());
        let severities: BTreeMap<&str, &str> = kind
            .codes
            .iter()
            .filter_map(|c| kind.severity_of(c).ok().map(|s| (c.as_str(), s)))
            .collect();
        manifest.push(serde_json::json!({
            "id": kind.id,
            "class": kind.class,
            "command": kind.command,
            "env": kind.env,
            "codes": severities,
            "files": files,
        }));
    }
    let manifest_path = manifest_path(out)?;
    if manifest_path.exists() {
        bail!(
            "{} exists; the manifest is never overwritten",
            manifest_path.display()
        );
    }
    write_workspace(&workspace, out)?;
    let document = serde_json::json!({
        "base": {
            "seed": options.seed,
            "threats": options.counts.threats,
            "objectives": options.counts.objectives,
            "rules": options.counts.rules,
            "layout": options.layout.name(),
        },
        "note": "each kind is applied to files no other kind touches, once (twice for a \
                 cross-file kind); kinds marked isolated are left out. The expectations are \
                 checked per kind in isolation (faults --check), not on this workspace.",
        "digest": workspace.digest(),
        "kinds": manifest,
    });
    let mut manifest_file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&manifest_path)
        .with_context(|| format!("cannot create {}", manifest_path.display()))?;
    std::io::Write::write_all(
        &mut manifest_file,
        (serde_json::to_string_pretty(&document)? + "\n").as_bytes(),
    )
    .with_context(|| format!("cannot write {}", manifest_path.display()))?;
    eprintln!(
        "corpus faults: {} kinds into {} (digest {}); manifest {}",
        manifest.len(),
        out.display(),
        workspace.digest(),
        manifest_path.display()
    );
    Ok(0)
}

fn coverage_command(args: &CoverageArgs) -> Result<u8> {
    let mode = if args.write {
        "write"
    } else if args.check {
        "check"
    } else {
        "print"
    };
    let dir = args.dir.clone().unwrap_or_else(corpora_dir);
    let catalogue = load_catalogue(&dir.join("faults.toml"))?;
    let codes_path = dir.join("codes.toml");
    let codes_text = std::fs::read_to_string(&codes_path)
        .with_context(|| format!("cannot read {}", codes_path.display()))?;
    let codes = coverage::Codes::parse(&codes_text)?;
    let report = coverage::report(&codes, &catalogue);
    let rendered = coverage::render(&report, &catalogue);
    let path = dir.join("COVERAGE.md");
    match mode {
        "write" => {
            std::fs::write(&path, &rendered)
                .with_context(|| format!("cannot write {}", path.display()))?;
            eprintln!("corpus coverage: wrote {}", path.display());
        }
        "check" => {
            let recorded = std::fs::read_to_string(&path).unwrap_or_default();
            if recorded != rendered {
                eprintln!(
                    "corpus coverage: {} is stale; run `cargo xtask corpus coverage --write`",
                    path.display()
                );
                return Ok(1);
            }
        }
        _ => print!("{rendered}"),
    }
    println!("{}", report.summary());
    Ok(u8::from(
        !report.missing.is_empty() || !report.problems.is_empty(),
    ))
}

fn clean_command(args: &CleanArgs) -> Result<u8> {
    let repo = args.repo.as_ref().context("--repo is required")?;
    let mut total = 0;
    for command in ["validate", "lint"] {
        let started = Instant::now();
        let args = [command.to_string()];
        let document = run_opentide(repo, &args, &BTreeMap::new())?;
        let elapsed = started.elapsed().as_secs_f64();
        let found = faults::findings(&document, &repo.to_string_lossy())?;
        let summary = document.get("summary").cloned().unwrap_or_default();
        if let Err(error) = require_checked(&document, None, command) {
            println!("{error:#}; summary {summary}");
            total += 1;
            continue;
        }
        println!(
            "{command}: {} finding(s) in {elapsed:.1} s; summary {summary}",
            found.len()
        );
        for finding in found.iter().take(20) {
            println!(
                "  {} {} {}",
                finding.severity,
                finding.code,
                finding.path.as_deref().unwrap_or("")
            );
        }
        total += found.iter().filter(|f| f.severity != "info").count();
    }
    Ok(u8::from(total > 0))
}

#[cfg(test)]
mod tests {
    use super::{
        Finding, Scratch, drop_notes, manifest_path, require_checked, require_run, run_env,
    };
    use std::collections::BTreeMap;
    use std::path::Path;

    #[test]
    fn a_kind_that_sets_a_proxy_gets_only_its_own() {
        let map = |pairs: &[(&str, &str)]| -> BTreeMap<String, String> {
            pairs
                .iter()
                .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
                .collect()
        };
        let inherited = map(&[
            ("HOME", "/h"),
            ("NO_COLOR", ""),
            ("https_proxy", "http://proxy:1"),
            ("NO_PROXY", "example.com"),
            ("OPENTIDE_REPO_ROOT", "/elsewhere"),
            ("OPENTIDE_PROXY", "http://proxy:2"),
        ]);
        assert_eq!(
            run_env(
                inherited.clone(),
                &map(&[("HTTPS_PROXY", "http://127.0.0.1:9")])
            ),
            map(&[
                ("HOME", "/h"),
                ("NO_COLOR", "1"),
                ("HTTPS_PROXY", "http://127.0.0.1:9"),
            ])
        );
        // Without a proxy of its own a kind keeps the inherited ones.
        assert_eq!(
            run_env(inherited, &map(&[("HOME", "/own")])),
            map(&[
                ("HOME", "/own"),
                ("NO_COLOR", "1"),
                ("https_proxy", "http://proxy:1"),
                ("NO_PROXY", "example.com"),
            ])
        );
    }

    #[test]
    fn a_note_is_dropped_by_its_code_and_its_message() {
        let finding = |code: &str, message: &str, path: &str| Finding {
            code: code.to_owned(),
            severity: "info".to_owned(),
            path: Some(path.to_owned()),
            message: message.to_owned(),
        };
        let notes = [finding("a", "one", "x.yaml")];
        let mut found = vec![
            finding("a", "one", "renamed.yaml"),
            finding("a", "two", "x.yaml"),
            finding("b", "one", "x.yaml"),
            finding("b", "two", "x.yaml"),
        ];
        drop_notes(&mut found, &notes);
        let left: Vec<_> = found
            .iter()
            .map(|f| (f.code.as_str(), f.message.as_str()))
            .collect();
        assert_eq!(left, [("a", "two"), ("b", "one"), ("b", "two")]);
    }

    #[test]
    fn scratch_is_removed_unless_kept() {
        let base = tempfile::tempdir().unwrap();
        let kept = base.path().join("kept");
        let scratch = Scratch::new("xtask-scratch-test-", Some(&kept)).unwrap();
        assert_eq!(scratch.path, kept);
        drop(scratch);
        assert!(kept.is_dir(), "--keep keeps it");
        assert!(
            Scratch::new("xtask-scratch-test-", Some(&kept)).is_err(),
            "a kept run is never written over"
        );
        let scratch = Scratch::new("xtask-scratch-test-", None).unwrap();
        let path = scratch.path.clone();
        assert!(path.is_dir() && path.is_absolute());
        drop(scratch);
        assert!(!path.exists(), "a temporary directory goes with its guard");
    }

    #[test]
    fn a_run_that_checked_nothing_is_no_pass() {
        let validate = |objects: u64, failure: serde_json::Value| serde_json::json!({"summary": {"objects": objects, "files": 0}, "failure": failure});
        let ok = serde_json::Value::Null;
        assert!(require_checked(&validate(10, ok.clone()), Some(10), "x").is_ok());
        assert!(require_checked(&validate(0, ok.clone()), None, "x").is_err());
        assert!(require_checked(&validate(9, ok.clone()), Some(10), "x").is_err());
        let failed = serde_json::json!({"code": "config_parse"});
        assert!(require_checked(&validate(10, failed.clone()), Some(10), "x").is_err());
        let lint = serde_json::json!({"summary": {"files": 0}, "failure": null});
        assert!(require_checked(&lint, None, "lint").is_err());
        let cve = vec![
            "validate".to_string(),
            "--check".to_string(),
            "cve".to_string(),
        ];
        assert!(require_run(&validate(0, ok.clone()), &cve, 10, "x").is_ok());
        assert!(require_run(&validate(0, failed), &cve, 10, "x").is_err());
        assert!(require_run(&validate(0, ok), &["validate".to_string()], 10, "x").is_err());
    }

    #[test]
    fn the_manifest_sits_beside_the_workspace() {
        assert_eq!(
            manifest_path(Path::new("/tmp/x/faults/")).unwrap(),
            Path::new("/tmp/x/faults.faults.json")
        );
        assert_eq!(
            manifest_path(Path::new("ws")).unwrap(),
            Path::new("ws.faults.json")
        );
        assert!(manifest_path(Path::new("/")).is_err());
    }
}
