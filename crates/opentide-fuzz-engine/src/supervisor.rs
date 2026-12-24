//! `run`: the engine kept going for the whole time budget (#2762).
//!
//! LibAFL's in-process handler saves the input that crashed and ends the process. This module
//! is the process that outlives it, as libFuzzer's `-fork` is: it starts one `worker` for each
//! core, each with a folder of its own (`<out>/cores/<n>/`), and starts it again from its
//! on-disk corpus when it ends on a crash, at most [`MAX_RESTARTS`] times in a run, until the
//! time is up (or, with a plateau, until no core has found a new corpus entry for that long).
//! The cores read each other's `corpus/` folders through `SyncFromDiskStage`.
//!
//! After each worker ends, `crashes::collect` moves its crashes to `<out>/crashes/`, one per
//! signature. At the end the cores' corpora are merged into `<out>/corpus/`, which the next run
//! starts from.

use crate::crashes;
use crate::engine;
use crate::guard::Failure;
use crate::probe;
use anyhow::{Context, Result, bail};
use std::collections::{BTreeMap, HashSet};
use std::ffi::OsString;
use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant, SystemTime};

/// The most times a run starts a worker again, all cores together.
pub const MAX_RESTARTS: u32 = 100;

/// How long past the run's time a worker may go on before it is stopped: an input in flight (at
/// most the engine's two-second limit), the last `stats.json` and the process's end.
pub const GRACE: Duration = Duration::from_secs(5);

/// What `run` is given.
#[derive(Debug, Clone)]
pub struct Options {
    /// The engine to start the workers from.
    pub exe: PathBuf,
    /// The target.
    pub target: String,
    /// How long to fuzz.
    pub duration: Duration,
    /// Engine processes.
    pub cores: usize,
    /// The random seed; each core and each restart derives its own.
    pub seed: Option<u64>,
    /// Where `corpus/`, `crashes/` and `cores/` go.
    pub out: PathBuf,
    /// More files and folders to start from.
    pub seeds: Vec<PathBuf>,
    /// Stop once every running core has fuzzed this long with no new corpus entry on any core.
    /// Loading the corpus is not fuzzing ([`engine::Stats::fuzz_ms`]).
    pub plateau: Option<Duration>,
    /// The most restarts.
    pub max_restarts: u32,
    /// The workers' resident-set cap in megabytes (0: none).
    pub rss_limit_mb: u64,
    /// The CPU time one run of a worker may use (see [`crate::guard::wall_limit`]).
    pub timeout: Duration,
    /// Whether workers prune the counters no input touches.
    pub prune: bool,
    /// The size of the pieces they prune in.
    pub chunk: usize,
    /// Inputs a pruned round runs before every counter is observed again.
    pub recheck_execs: u64,
    /// Entries one comparison site may log between clears (0: no bound).
    pub cmp_per_site: u8,
}

/// Why a run ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ended {
    /// The time was up.
    TimeUp,
    /// No new corpus entry for the plateau's length of fuzzing.
    Plateau,
    /// The restarts were used up.
    RestartsExhausted,
}

/// What one core did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Core {
    /// Inputs run, over every process of the core.
    pub executions: u64,
    /// Milliseconds its workers ran.
    pub elapsed_ms: u64,
    /// Workers started again after a crash.
    pub restarts: u32,
    /// Whether a worker was still running at the deadline and the grace period, and was stopped.
    /// Its corpus is on disk and its `stats.json` is the last it wrote.
    pub overran: bool,
    /// Corpus entries in its folder at the end.
    pub corpus: usize,
    /// Entries it found first (the others it took from a core that had).
    pub found: usize,
    /// Edges its last process had covered.
    pub edges: usize,
    /// Inputs its fuzzing loops ran, over every process: the load of the corpus left out.
    pub fuzz_executions: u64,
    /// Milliseconds of its fuzzing loops, over every process, the load left out.
    pub fuzz_ms: u64,
}

/// What a run did.
#[derive(Debug)]
pub struct Report {
    /// Why it ended.
    pub ended: Ended,
    /// Seconds it took.
    pub elapsed: Duration,
    /// Each core.
    pub cores: Vec<Core>,
    /// Entries in `<out>/corpus` after the merge.
    pub corpus: usize,
    /// The signatures kept in `<out>/crashes`.
    pub signatures: Vec<String>,
}

impl Report {
    /// Restarts, over every core.
    #[must_use]
    pub fn restarts(&self) -> u32 {
        self.cores.iter().map(|core| core.restarts).sum()
    }
}

/// The seed of a core's `restart`th process.
fn derive_seed(seed: u64, core: usize, restart: u32) -> u64 {
    seed.wrapping_add((core as u64).wrapping_mul(1_000_003))
        .wrapping_add(u64::from(restart).wrapping_mul(7_919))
}

/// The names of the files of `dir` (not hidden).
fn names(dir: &Path) -> Vec<OsString> {
    std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|entry| entry.path().is_file())
        .map(|entry| entry.file_name())
        .filter(|name| !name.to_string_lossy().starts_with('.'))
        .collect()
}

/// Whether the core's folder holds a corpus a worker can start from.
fn has_corpus(core: &Path) -> bool {
    !names(&core.join("corpus")).is_empty()
}

/// The files the cores of `out` hold, and when each was written.
fn modified(path: &Path) -> SystemTime {
    std::fs::metadata(path)
        .and_then(|meta| meta.modified())
        .unwrap_or(SystemTime::UNIX_EPOCH)
}

struct Shared<'a> {
    options: &'a Options,
    deadline: Instant,
    stop: AtomicBool,
    restarts: AtomicU32,
    exhausted: AtomicBool,
    failed: Mutex<Option<String>>,
    crashes: Mutex<()>,
    signatures: Mutex<Vec<String>>,
}

/// The command that starts `index`'s worker for `seconds`, its `restarts`th process.
fn worker_command(
    options: &Options,
    index: usize,
    dir: &Path,
    seconds: u64,
    restarts: u32,
) -> Command {
    let mut command = Command::new(&options.exe);
    command
        .arg("worker")
        .arg(&options.target)
        .args(["--seconds", &seconds.to_string()])
        .arg("--out")
        .arg(dir)
        .args(["--rss-limit-mb", &options.rss_limit_mb.to_string()])
        .args(["--timeout-ms", &options.timeout.as_millis().to_string()])
        .args(["--prune-chunk", &options.chunk.to_string()])
        .args(["--recheck-execs", &options.recheck_execs.to_string()])
        .args(["--cmp-per-site", &options.cmp_per_site.to_string()]);
    if !options.prune {
        command.arg("--no-prune");
    }
    if let Some(seed) = options.seed {
        command.args(["--seed", &derive_seed(seed, index, restarts).to_string()]);
    }
    for peer in (0..options.cores).filter(|peer| *peer != index) {
        command.arg("--sync").arg(
            options
                .out
                .join("cores")
                .join(peer.to_string())
                .join("corpus"),
        );
    }
    // The seeds start a core that has no corpus of its own: its first process. A restarted
    // process loads what its own folder holds, which has them already.
    if !has_corpus(dir) {
        command.arg("--");
        command.args(&options.seeds);
        if !names(&options.out.join("corpus")).is_empty() {
            command.arg(options.out.join("corpus"));
        }
    }
    command
}

/// How a worker ended.
struct Stopped {
    status: std::process::ExitStatus,
    /// It was stopped for outstaying the deadline and the grace period.
    overran: bool,
}

/// Runs the worker `command` with its output in `log`, until it ends, the run is stopped, or the
/// deadline and [`GRACE`] have passed (the worker ends itself at the deadline; this is the bound
/// for one that cannot).
fn run_worker(shared: &Shared<'_>, mut command: Command, log: &Path) -> Result<Stopped> {
    let log = File::options().create(true).append(true).open(log)?;
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::from(log))
        .spawn()
        .context("start a worker")?;
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(Stopped {
                status,
                overran: false,
            });
        }
        let overran = Instant::now() >= shared.deadline + GRACE;
        if overran || shared.stop.load(Ordering::Acquire) {
            let _ = child.kill();
            return Ok(Stopped {
                status: child.wait()?,
                overran,
            });
        }
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// Moves the crashes the core's last worker saved into the run's, one for a signature.
fn keep_crashes(shared: &Shared<'_>, dir: &Path) -> Result<()> {
    let options = shared.options;
    let held = shared
        .crashes
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    let probe_one = |path: &Path| -> Option<Failure> {
        probe::probe(&options.exe, &options.target, path, options.rss_limit_mb)
            .ok()
            .flatten()
    };
    let collected = crashes::collect(
        &dir.join("crashes"),
        &options.out.join("crashes"),
        &options.target,
        &probe_one,
    )?;
    drop(held);
    shared
        .signatures
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .extend(collected.new_signatures);
    Ok(())
}

/// `remaining` in whole seconds, rounded up: the budget a worker is started with.
fn whole_seconds(remaining: Duration) -> u64 {
    remaining.as_secs() + u64::from(remaining.subsec_nanos() > 0)
}

/// One core's loop: a worker, and another after each crash, until the time is up.
fn core_loop(shared: &Shared<'_>, index: usize) -> Core {
    let options = shared.options;
    let dir = options.out.join("cores").join(index.to_string());
    let mut core = Core::default();
    let log = dir.join("worker.log");
    loop {
        let now = Instant::now();
        if shared.stop.load(Ordering::Acquire) || now >= shared.deadline {
            break;
        }
        let remaining = shared.deadline - now;
        let seconds = whole_seconds(remaining);
        let command = worker_command(options, index, &dir, seconds, core.restarts);
        let _ = std::fs::remove_file(dir.join("stats.json"));
        let spawned = Instant::now();
        let ended = match run_worker(shared, command, &log) {
            Ok(ended) => ended,
            Err(error) => {
                fail(shared, format!("core {index}: {error:#}"));
                break;
            }
        };
        if let Some(stats) = engine::read_stats(&dir) {
            core.executions += stats.executions;
            core.edges = stats.edges;
            core.fuzz_executions += stats.fuzz_executions;
            core.fuzz_ms += stats.fuzz_ms;
        }
        core.elapsed_ms += u64::try_from(spawned.elapsed().as_millis()).unwrap_or(u64::MAX);
        core.overran |= ended.overran;
        let status = ended.status;
        // Crashes first: the ones this process saved.
        if let Err(error) = keep_crashes(shared, &dir) {
            fail(
                shared,
                format!("core {index}: collect the crashes: {error:#}"),
            );
            break;
        }
        match status.code() {
            Some(0) => break,
            // Stopped at the deadline: not a crash, and no process starts after it.
            _ if ended.overran => break,
            Some(2) => {
                fail(
                    shared,
                    format!("core {index}: the worker failed: {}", tail(&log)),
                );
                break;
            }
            _ => {
                if shared.stop.load(Ordering::Acquire) {
                    break;
                }
                if shared.restarts.fetch_add(1, Ordering::AcqRel) >= options.max_restarts {
                    shared.exhausted.store(true, Ordering::Release);
                    shared.stop.store(true, Ordering::Release);
                    break;
                }
                core.restarts += 1;
            }
        }
    }
    core
}

/// The last lines of a worker's log, for an error.
fn tail(log: &Path) -> String {
    let text = std::fs::read_to_string(log).unwrap_or_default();
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(5)..].join(" | ")
}

fn fail(shared: &Shared<'_>, message: String) {
    shared
        .failed
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .get_or_insert(message);
    shared.stop.store(true, Ordering::Release);
}

/// Copies each core's corpus into `<out>/corpus`, and counts what each core found first.
fn merge(options: &Options, cores: &mut [Core]) -> Result<usize> {
    let merged = options.out.join("corpus");
    std::fs::create_dir_all(&merged)?;
    // name -> (core, written at) of the earliest copy
    let mut first: BTreeMap<OsString, (usize, SystemTime)> = BTreeMap::new();
    for (index, core) in cores.iter_mut().enumerate() {
        let dir = options
            .out
            .join("cores")
            .join(index.to_string())
            .join("corpus");
        let present = names(&dir);
        core.corpus = present.len();
        for name in present {
            let written = modified(&dir.join(&name));
            let target = merged.join(&name);
            if !target.exists() {
                std::fs::copy(dir.join(&name), &target)?;
            }
            first
                .entry(name)
                .and_modify(|best| {
                    if written < best.1 {
                        *best = (index, written);
                    }
                })
                .or_insert((index, written));
        }
    }
    for (index, _) in first.values() {
        cores[*index].found += 1;
    }
    Ok(names(&merged).len())
}

/// How long each core has fuzzed since any core made a new corpus entry, by its worker's
/// [`engine::Stats::fuzz_ms`]: the load of the corpus (the first one, a restarted worker's and a
/// scan's) does not count, so a target that loads for longer than the plateau is not on one.
#[derive(Debug)]
struct Quiet {
    /// Each core's `fuzz_ms` as last read, of its worker of the time.
    seen: Vec<u64>,
    /// Each core's fuzzing time since the last new entry.
    quiet: Vec<Duration>,
}

impl Quiet {
    fn new(cores: usize) -> Self {
        Self {
            seen: vec![0; cores],
            quiet: vec![Duration::ZERO; cores],
        }
    }

    /// Takes in `core`'s latest `fuzz_ms`; less than the last one is another worker's.
    fn fuzzed(&mut self, core: usize, fuzz_ms: u64) {
        let more = fuzz_ms.checked_sub(self.seen[core]).unwrap_or(fuzz_ms);
        self.seen[core] = fuzz_ms;
        self.quiet[core] += Duration::from_millis(more);
    }

    /// A core made a new corpus entry.
    fn found(&mut self) {
        self.quiet.fill(Duration::ZERO);
    }

    /// The least any of the `running` cores has fuzzed without one (zero when none runs).
    fn shortest(&self, running: impl Iterator<Item = usize>) -> Duration {
        running
            .map(|core| self.quiet[core])
            .min()
            .unwrap_or_default()
    }
}

/// Whether the run is on a plateau of `plateau` now, `quiet` being how long every core has
/// fuzzed with no new corpus entry. It stops the run, once: `false` when something else has stopped it already.
fn plateau_reached(quiet: Duration, plateau: Duration, stop: &AtomicBool) -> bool {
    quiet >= plateau && !stop.swap(true, Ordering::AcqRel)
}

/// Runs the engine on the target for the time given, on `options.cores` cores.
///
/// # Errors
/// When a folder cannot be made, a worker cannot be started or ends with an engine error.
pub fn run(options: &Options) -> Result<Report> {
    if options.cores == 0 {
        bail!("--cores is at least 1");
    }
    let started = Instant::now();
    std::fs::create_dir_all(&options.out).with_context(|| options.out.display().to_string())?;
    // A run starts from what the last one merged into `corpus/`; its cores' folders are scratch.
    let cores_dir = options.out.join("cores");
    if cores_dir.exists() {
        std::fs::remove_dir_all(&cores_dir).context("clear the cores of the earlier run")?;
    }
    // Every core's corpus folder exists before any worker reads its peers'.
    for index in 0..options.cores {
        std::fs::create_dir_all(cores_dir.join(index.to_string()).join("corpus"))?;
    }
    let shared = Shared {
        options,
        deadline: started + options.duration,
        stop: AtomicBool::new(false),
        restarts: AtomicU32::new(0),
        exhausted: AtomicBool::new(false),
        failed: Mutex::new(None),
        crashes: Mutex::new(()),
        signatures: Mutex::new(Vec::new()),
    };
    let mut plateaued = false;
    let mut cores = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..options.cores)
            .map(|index| {
                let shared = &shared;
                scope.spawn(move || core_loop(shared, index))
            })
            .collect();
        // The plateau: a corpus entry is a new edge (or a new hit count), so the run is on one
        // while no core has made a file for that much fuzzing.
        let mut seen: HashSet<OsString> = HashSet::new();
        let mut quiet = Quiet::new(options.cores);
        while !handles
            .iter()
            .all(std::thread::ScopedJoinHandle::is_finished)
        {
            std::thread::sleep(Duration::from_millis(250));
            let Some(plateau) = options.plateau else {
                continue;
            };
            let mut found = false;
            for index in 0..options.cores {
                let dir = options.out.join("cores").join(index.to_string());
                if let Some(stats) = engine::read_stats(&dir) {
                    quiet.fuzzed(index, stats.fuzz_ms);
                }
                for name in names(&dir.join("corpus")) {
                    found |= seen.insert(name);
                }
            }
            if found {
                quiet.found();
            }
            let running = (0..options.cores).filter(|index| !handles[*index].is_finished());
            if plateau_reached(quiet.shortest(running), plateau, &shared.stop) {
                plateaued = true;
            }
        }
        handles
            .into_iter()
            .map(|handle| handle.join().unwrap_or_default())
            .collect::<Vec<Core>>()
    });
    if let Some(message) = shared
        .failed
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .take()
    {
        bail!("{message}");
    }
    let corpus = merge(options, &mut cores)?;
    let ended = if shared.exhausted.load(Ordering::Acquire) {
        Ended::RestartsExhausted
    } else if plateaued {
        Ended::Plateau
    } else {
        Ended::TimeUp
    };
    let mut signatures = shared
        .signatures
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner);
    signatures.sort();
    signatures.dedup();
    Ok(Report {
        ended,
        elapsed: started.elapsed(),
        cores,
        corpus,
        signatures,
    })
}

/// The report as `<out>/stats/summary.json`, for the nightly's throughput table (#2890): inputs
/// and seconds of the whole run (`executions`, `seconds`: loading the seeds and the corpus
/// included, and the merge after), inputs and seconds of the fuzzing loops alone
/// (`fuzz_executions`, the cores added up; `fuzz_seconds`, the longest core), corpus, edges at the
/// end (the most any core covered) and restarts. A rate is judged on the fuzzing figures: a slow
/// start (a large corpus to load) is not a slow target.
#[must_use]
pub fn summary_json(report: &Report) -> String {
    let executions: u64 = report.cores.iter().map(|core| core.executions).sum();
    let edges = report
        .cores
        .iter()
        .map(|core| core.edges)
        .max()
        .unwrap_or(0);
    let ended = match report.ended {
        Ended::TimeUp => "time",
        Ended::Plateau => "plateau",
        Ended::RestartsExhausted => "restarts",
    };
    let fuzz_executions: u64 = report.cores.iter().map(|core| core.fuzz_executions).sum();
    let fuzz_ms = report
        .cores
        .iter()
        .map(|core| core.fuzz_ms)
        .max()
        .unwrap_or(0);
    serde_json::json!({
        "fuzz_executions": fuzz_executions,
        "fuzz_seconds": Duration::from_millis(fuzz_ms).as_secs_f64(),
        "executions": executions,
        "seconds": report.elapsed.as_secs_f64(),
        "cores": report.cores.len(),
        "corpus": report.corpus,
        "edges": edges,
        "restarts": report.restarts(),
        "ended": ended,
    })
    .to_string()
}

/// The report as the lines `cargo xtask fuzz run` prints.
#[must_use]
#[expect(clippy::cast_precision_loss, reason = "a rate for the log")]
pub fn render(report: &Report) -> String {
    use std::fmt::Write;
    let mut text = String::new();
    let ended = match report.ended {
        Ended::TimeUp => "the time was up",
        Ended::Plateau => "no new corpus entry for the plateau's length",
        Ended::RestartsExhausted => "the restarts were used up",
    };
    let _ = writeln!(
        text,
        "fuzz: {:.0} s, {} core(s), {} restart(s), ended: {ended}",
        report.elapsed.as_secs_f64(),
        report.cores.len(),
        report.restarts()
    );
    for index in (0..report.cores.len()).filter(|index| report.cores[*index].overran) {
        let _ = writeln!(
            text,
            "fuzz: core {index}: still running {} s past the time, stopped",
            GRACE.as_secs()
        );
    }
    let mut total = 0;
    for (index, core) in report.cores.iter().enumerate() {
        total += core.executions;
        let seconds = (core.elapsed_ms as f64 / 1000.0).max(f64::EPSILON);
        let _ = writeln!(
            text,
            "fuzz: core {index}: {} execs, {:.0} execs/s, {} restart(s), corpus {} ({} found here, {} from the other cores)",
            core.executions,
            core.executions as f64 / seconds,
            core.restarts,
            core.corpus,
            core.found,
            core.corpus.saturating_sub(core.found)
        );
    }
    let _ = writeln!(
        text,
        "fuzz: {total} execs in all, corpus {}, {} crash signature(s)",
        report.corpus,
        report.signatures.len()
    );
    for signature in &report.signatures {
        let _ = writeln!(text, "fuzz: crash: {signature}");
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A worker that writes its figures and a corpus entry, then never ends: `exec` makes the
    /// process the one `run_worker` kills.
    const STUCK: &str = "#!/bin/sh\n\
        while [ \"$1\" != \"--out\" ]; do shift; done\n\
        out=$2\n\
        echo '{\"executions\":7,\"elapsed_ms\":1,\"corpus\":1,\"edges\":1}' > \"$out/stats.json\"\n\
        echo kept > \"$out/corpus/entry\"\n\
        exec sleep 20\n";

    #[test]
    fn a_worker_that_cannot_end_is_killed_at_the_deadline_plus_the_grace_and_its_work_is_kept() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().expect("a temporary directory");
        let exe = dir.path().join("stuck-worker");
        std::fs::write(&exe, STUCK).expect("the stand-in");
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).expect("chmod");
        let mut options = Options {
            exe,
            target: String::from("plant-bytes"),
            duration: Duration::from_secs(1),
            cores: 1,
            seed: Some(1),
            out: dir.path().join("run"),
            seeds: Vec::new(),
            plateau: None,
            max_restarts: 10,
            rss_limit_mb: 0,
            timeout: crate::guard::EXEC_TIMEOUT,
            prune: true,
            chunk: 256,
            recheck_execs: 1000,
            cmp_per_site: 0,
        };
        let report = run(&options).expect("the run ends");
        let wanted = options.duration + GRACE;
        assert!(
            report.elapsed >= wanted,
            "killed early: {:?}",
            report.elapsed
        );
        assert!(
            report.elapsed < wanted + Duration::from_secs(3),
            "killed late: {:?}",
            report.elapsed
        );
        assert!(report.cores[0].overran, "{report:?}");
        assert_eq!(report.restarts(), 0, "{report:?}");
        assert_eq!(report.ended, Ended::TimeUp);
        assert!(report.signatures.is_empty(), "{report:?}");
        assert_eq!(report.cores[0].executions, 7, "the last stats are kept");
        assert!(render(&report).contains("stopped"), "{}", render(&report));
        let core = options.out.join("cores/0");
        assert!(core.join("stats.json").is_file());
        assert_eq!(
            std::fs::read_to_string(core.join("corpus/entry")).expect("kept"),
            "kept\n"
        );
        assert_eq!(report.corpus, 1, "the merge has it");
        // A worker that ends before the grace is not marked.
        options.exe = PathBuf::from("/bin/true");
        options.duration = Duration::from_secs(1);
        let quick = run(&options).expect("the run ends");
        assert!(!quick.cores[0].overran, "{quick:?}");
    }

    /// Options for a run of the stand-in worker `script`, written to `dir/worker.sh`.
    fn stand_in(dir: &Path, script: &str, seconds: u64) -> Options {
        use std::os::unix::fs::PermissionsExt;
        let exe = dir.join("worker.sh");
        std::fs::write(&exe, script).expect("the stand-in");
        std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o755)).expect("chmod");
        Options {
            exe,
            target: String::from("plant-bytes"),
            duration: Duration::from_secs(seconds),
            cores: 1,
            seed: Some(5),
            out: dir.join("run"),
            seeds: Vec::new(),
            plateau: None,
            max_restarts: 10,
            rss_limit_mb: 0,
            timeout: crate::guard::EXEC_TIMEOUT,
            prune: true,
            chunk: 256,
            recheck_execs: 1000,
            cmp_per_site: 0,
        }
    }

    /// A stand-in that appends its arguments, one process a line, to `<out>/args.log`, then
    /// runs `rest`.
    fn recording(rest: &str) -> String {
        format!(
            "#!/bin/sh\nargs=\"$*\"\nwhile [ \"$1\" != \"--out\" ]; do shift; done\nout=$2\n\
             echo \"$args\" >> \"$out/args.log\"\n{rest}\n"
        )
    }

    fn lines(path: &Path) -> Vec<String> {
        std::fs::read_to_string(path)
            .expect("the log")
            .lines()
            .map(str::to_string)
            .collect()
    }

    /// The value after `flag` in a recorded command line.
    fn after<'a>(line: &'a str, flag: &str) -> Option<&'a str> {
        let words: Vec<&str> = line.split(' ').collect();
        let at = words.iter().position(|word| *word == flag)?;
        words.get(at + 1).copied()
    }

    #[test]
    fn a_seed_is_derived_from_the_core_and_the_restart() {
        assert_eq!(derive_seed(10, 0, 0), 10);
        assert_eq!(derive_seed(10, 2, 3), 10 + 2 * 1_000_003 + 3 * 7_919);
        assert_eq!(derive_seed(u64::MAX, 1, 1), 1_000_003 + 7_919 - 1);
    }

    #[test]
    fn the_budget_is_rounded_up_to_whole_seconds() {
        assert_eq!(whole_seconds(Duration::ZERO), 0);
        assert_eq!(whole_seconds(Duration::from_secs(3)), 3);
        assert_eq!(whole_seconds(Duration::from_millis(2_001)), 3);
        assert_eq!(whole_seconds(Duration::from_nanos(1)), 1);
        assert_eq!(whole_seconds(Duration::new(2, 999_999_999)), 3);
    }

    #[test]
    fn a_worker_command_names_its_target_folder_peers_and_limits() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let mut options = stand_in(dir.path(), "", 1);
        options.cores = 3;
        options.rss_limit_mb = 512;
        options.timeout = Duration::from_millis(1234);
        options.chunk = 64;
        options.recheck_execs = 99;
        options.cmp_per_site = 4;
        let core = options.out.join("cores/1");
        let command = worker_command(&options, 1, &core, 9, 2);
        let args: Vec<String> = command
            .get_args()
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect();
        let line = args.join(" ");
        assert_eq!(args[0], "worker");
        assert_eq!(args[1], "plant-bytes");
        assert_eq!(after(&line, "--seconds"), Some("9"));
        assert_eq!(after(&line, "--out"), Some(core.to_str().expect("UTF-8")));
        assert_eq!(after(&line, "--rss-limit-mb"), Some("512"));
        assert_eq!(after(&line, "--timeout-ms"), Some("1234"));
        assert_eq!(after(&line, "--prune-chunk"), Some("64"));
        assert_eq!(after(&line, "--recheck-execs"), Some("99"));
        assert_eq!(after(&line, "--cmp-per-site"), Some("4"));
        assert_eq!(
            after(&line, "--seed"),
            Some(derive_seed(5, 1, 2).to_string().as_str())
        );
        assert!(!args.contains(&"--no-prune".to_string()), "{line}");
        // Every core but its own is a peer to sync from.
        let peers: Vec<&String> = args
            .iter()
            .enumerate()
            .filter(|(_, arg)| *arg == "--sync")
            .map(|(at, _)| &args[at + 1])
            .collect();
        let corpus = |n: &str| {
            options
                .out
                .join("cores")
                .join(n)
                .join("corpus")
                .to_string_lossy()
                .into_owned()
        };
        assert_eq!(peers, [&corpus("0"), &corpus("2")]);
        options.prune = false;
        options.seed = None;
        let command = worker_command(&options, 1, &core, 9, 2);
        let args: Vec<_> = command
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert!(args.contains(&"--no-prune".to_string()));
        assert!(!args.contains(&"--seed".to_string()));
    }

    #[test]
    fn seeds_start_a_core_that_has_no_corpus_and_a_corpus_after_them() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let mut options = stand_in(dir.path(), "", 1);
        options.cores = 1;
        options.seeds = vec![PathBuf::from("/seed/a"), PathBuf::from("/seed/b")];
        let core = options.out.join("cores/0");
        std::fs::create_dir_all(core.join("corpus")).expect("the core's corpus");
        let args = |options: &Options| -> Vec<String> {
            worker_command(options, 0, &core, 1, 0)
                .get_args()
                .map(|arg| arg.to_string_lossy().into_owned())
                .collect()
        };
        let tail_after_dashes = |args: &[String]| -> Option<Vec<String>> {
            args.iter()
                .position(|arg| arg == "--")
                .map(|at| args[at + 1..].to_vec())
        };
        // No corpus anywhere: the seeds alone.
        assert_eq!(
            tail_after_dashes(&args(&options)),
            Some(vec!["/seed/a".to_string(), "/seed/b".to_string()])
        );
        // A merged corpus of an earlier run follows the seeds.
        let merged = options.out.join("corpus");
        std::fs::create_dir_all(&merged).expect("the merged corpus");
        std::fs::write(merged.join(".hidden"), "x").expect("a hidden file");
        assert_eq!(
            tail_after_dashes(&args(&options)).expect("seeds").len(),
            2,
            "a hidden file is not a corpus entry"
        );
        std::fs::write(merged.join("entry"), "x").expect("an entry");
        assert_eq!(
            tail_after_dashes(&args(&options)),
            Some(vec![
                "/seed/a".to_string(),
                "/seed/b".to_string(),
                merged.to_string_lossy().into_owned()
            ])
        );
        // A core with a corpus of its own starts from it: no seeds.
        assert!(!has_corpus(&core));
        std::fs::write(core.join("corpus/own"), "x").expect("its own entry");
        assert!(has_corpus(&core));
        assert_eq!(tail_after_dashes(&args(&options)), None);
    }

    #[test]
    fn a_worker_that_ends_well_is_not_started_again() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let options = stand_in(dir.path(), &recording("sleep 0.2\nexit 0"), 5);
        let report = run(&options).expect("the run ends");
        assert_eq!(lines(&options.out.join("cores/0/args.log")).len(), 1);
        assert_eq!(report.restarts(), 0);
        assert_eq!(report.ended, Ended::TimeUp);
        assert!(!report.cores[0].overran);
        assert!(report.cores[0].elapsed_ms >= 200, "{report:?}");
    }

    #[test]
    fn a_worker_that_crashes_is_started_again_with_a_new_seed_until_the_restarts_are_used() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let mut options = stand_in(dir.path(), &recording("exit 1"), 30);
        options.max_restarts = 3;
        let report = run(&options).expect("the run ends");
        assert_eq!(report.ended, Ended::RestartsExhausted);
        assert_eq!(report.restarts(), 3, "{report:?}");
        assert_eq!(report.cores[0].restarts, 3);
        let log = lines(&options.out.join("cores/0/args.log"));
        assert_eq!(
            log.len(),
            4,
            "the first process and three restarts: {log:?}"
        );
        let seeds: Vec<Option<&str>> = log.iter().map(|line| after(line, "--seed")).collect();
        let wanted: Vec<String> = (0..4).map(|n| derive_seed(5, 0, n).to_string()).collect();
        assert_eq!(
            seeds,
            wanted
                .iter()
                .map(|seed| Some(seed.as_str()))
                .collect::<Vec<_>>()
        );
        assert!(report.elapsed < Duration::from_secs(10), "{report:?}");
    }

    #[test]
    fn a_run_with_no_restarts_allowed_ends_at_the_first_crash() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let mut options = stand_in(dir.path(), &recording("exit 1"), 30);
        options.max_restarts = 0;
        let report = run(&options).expect("the run ends");
        assert_eq!(report.ended, Ended::RestartsExhausted);
        assert_eq!(report.restarts(), 0);
        assert_eq!(lines(&options.out.join("cores/0/args.log")).len(), 1);
    }

    #[test]
    fn a_worker_that_fails_with_an_engine_error_ends_the_run_with_its_log() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let script = recording("for n in 1 2 3 4 5 6 7; do echo \"line $n\" >&2; done\nexit 2");
        let options = stand_in(dir.path(), &script, 30);
        let started = Instant::now();
        let error = run(&options).expect_err("an engine error is an error");
        let message = format!("{error:#}");
        assert_eq!(
            message,
            "core 0: the worker failed: line 3 | line 4 | line 5 | line 6 | line 7"
        );
        assert!(started.elapsed() < Duration::from_secs(10));
        assert_eq!(lines(&options.out.join("cores/0/args.log")).len(), 1);
    }

    #[test]
    fn the_tail_is_the_last_five_lines_of_the_log() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let log = dir.path().join("log");
        assert_eq!(tail(&log), "", "no log");
        std::fs::write(&log, "one\ntwo\n").expect("the log");
        assert_eq!(tail(&log), "one | two");
        std::fs::write(&log, "1\n2\n3\n4\n5\n6\n").expect("the log");
        assert_eq!(tail(&log), "2 | 3 | 4 | 5 | 6");
    }

    #[test]
    fn a_core_adds_up_the_figures_of_each_of_its_processes() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let script = recording(
            "echo '{\"executions\":7,\"elapsed_ms\":1,\"corpus\":1,\"edges\":4,\"fuzz_executions\":3,\"fuzz_ms\":5}' > \"$out/stats.json\"\n\
             n=$(cat \"$out/n\" 2>/dev/null || echo 0)\n\
             echo $((n + 1)) > \"$out/n\"\n\
             sleep 0.2\n\
             if [ \"$n\" -lt 2 ]; then exit 1; fi\n\
             exit 0",
        );
        let options = stand_in(dir.path(), &script, 30);
        let report = run(&options).expect("the run ends");
        let core = &report.cores[0];
        assert_eq!(core.restarts, 2, "{report:?}");
        assert_eq!(core.executions, 21, "three processes of 7");
        assert_eq!(core.fuzz_executions, 9);
        assert_eq!(core.fuzz_ms, 15);
        assert_eq!(core.edges, 4, "the last process's, not a sum");
        assert!(
            core.elapsed_ms >= 600,
            "three processes of 200 ms: {report:?}"
        );
        assert!(core.elapsed_ms < 10_000, "{report:?}");
        assert_eq!(report.ended, Ended::TimeUp);
    }

    #[test]
    fn a_worker_is_started_with_what_is_left_of_the_time() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let options = stand_in(dir.path(), &recording("exit 0"), 3);
        run(&options).expect("the run ends");
        let log = lines(&options.out.join("cores/0/args.log"));
        assert_eq!(after(&log[0], "--seconds"), Some("3"), "{log:?}");
    }

    #[test]
    fn a_stopped_run_starts_no_worker() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let options = stand_in(dir.path(), &recording("exit 0"), 0);
        let report = run(&options).expect("the run ends");
        assert!(!options.out.join("cores/0/args.log").exists());
        assert_eq!(report.restarts(), 0);
        assert_eq!(report.ended, Ended::TimeUp);
    }

    #[test]
    fn a_plateau_ends_the_run_and_a_run_with_new_entries_is_not_on_one() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        // No entry is ever written: a plateau of one second of fuzzing ends the run long before
        // 30.
        let fuzzing = "echo '{\"executions\":1,\"elapsed_ms\":1,\"corpus\":1,\"edges\":1,\"fuzz_ms\":1500}' > \"$out/stats.json\"\nexec sleep 30";
        let mut options = stand_in(dir.path(), &recording(fuzzing), 30);
        options.plateau = Some(Duration::from_secs(1));
        let report = run(&options).expect("the run ends");
        assert_eq!(report.ended, Ended::Plateau);
        assert!(report.elapsed < Duration::from_secs(10), "{report:?}");
        // A long plateau is not reached: the worker ends and the time was up.
        let other = tempfile::tempdir().expect("a temporary directory");
        let mut options = stand_in(other.path(), &recording("sleep 1\nexit 0"), 30);
        options.plateau = Some(Duration::from_secs(60));
        let report = run(&options).expect("the run ends");
        assert_eq!(report.ended, Ended::TimeUp, "{report:?}");
    }

    /// A worker that loads its corpus for longer than the plateau (`fuzz_ms` stays 0), then
    /// fuzzes, finding nothing new.
    const SLOW_LOAD: &str = "\
        put() { echo \"{\\\"executions\\\":1,\\\"elapsed_ms\\\":1,\\\"corpus\\\":1,\\\"edges\\\":1,\\\"fuzz_ms\\\":$1}\" > \"$out/stats.tmp\"; mv \"$out/stats.tmp\" \"$out/stats.json\"; }\n\
        echo kept > \"$out/corpus/entry\"\n\
        put 0\n\
        sleep 1.6\n\
        for ms in 300 600 900 1200 1500 1800 2100 2400 2700 3000; do put $ms; sleep 0.3; done\n\
        exec sleep 20";

    #[test]
    fn a_load_longer_than_the_plateau_is_not_part_of_it() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let mut options = stand_in(dir.path(), &recording(SLOW_LOAD), 30);
        options.plateau = Some(Duration::from_secs(1));
        let report = run(&options).expect("the run ends");
        assert_eq!(report.ended, Ended::Plateau, "{report:?}");
        assert!(report.cores[0].fuzz_ms >= 1000, "it fuzzed: {report:?}");
        assert!(report.elapsed < Duration::from_secs(10), "{report:?}");
    }

    #[test]
    fn a_core_that_never_finishes_loading_has_no_plateau_and_no_fuzzing_time() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let loading = "echo '{\"executions\":1,\"elapsed_ms\":1,\"corpus\":1,\"edges\":1}' > \"$out/stats.json\"\nexec sleep 2";
        let mut options = stand_in(dir.path(), &recording(loading), 2);
        options.plateau = Some(Duration::from_secs(1));
        let report = run(&options).expect("the run ends");
        assert_eq!(report.ended, Ended::TimeUp, "{report:?}");
        assert_eq!(report.cores[0].fuzz_ms, 0);
        assert!(summary_json(&report).contains("\"fuzz_seconds\":0.0"));
    }

    #[test]
    fn the_quiet_time_is_the_fuzzing_time_of_the_quietest_running_core() {
        let mut quiet = Quiet::new(2);
        let ms = Duration::from_millis;
        quiet.fuzzed(0, 500);
        assert_eq!(quiet.shortest(0..2), Duration::ZERO, "core 1 is loading");
        assert_eq!(quiet.shortest(0..1), ms(500), "core 1 has ended");
        assert_eq!(quiet.shortest(0..0), Duration::ZERO);
        quiet.fuzzed(1, 200);
        quiet.fuzzed(1, 300);
        assert_eq!(quiet.shortest(0..2), ms(300));
        quiet.found();
        assert_eq!(quiet.shortest(0..2), Duration::ZERO);
        quiet.fuzzed(0, 700);
        // A restarted worker counts from its own zero.
        quiet.fuzzed(1, 100);
        assert_eq!(quiet.shortest(0..2), ms(100));
    }

    #[test]
    fn the_merge_credits_a_name_to_the_core_that_wrote_it_first() {
        use std::fs::FileTimes;
        let dir = tempfile::tempdir().expect("a temporary directory");
        let options = stand_in(dir.path(), "", 1);
        let corpus = |index: usize| {
            options
                .out
                .join("cores")
                .join(index.to_string())
                .join("corpus")
        };
        let write = |index: usize, name: &str, age: u64| {
            std::fs::create_dir_all(corpus(index)).expect("the core's corpus");
            let file = File::create(corpus(index).join(name)).expect("an entry");
            file.set_times(
                FileTimes::new().set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(age)),
            )
            .expect("its time");
        };
        write(0, "later", 200);
        write(1, "later", 100);
        write(0, "later-still", 300);
        write(1, "later-still", 100);
        write(0, "tie", 100);
        write(1, "tie", 100);
        write(0, "earlier", 100);
        write(1, "earlier", 200);
        write(1, "alone", 5);
        let mut cores = vec![Core::default(), Core::default()];
        let merged = merge(&options, &mut cores).expect("the merge");
        assert_eq!(merged, 5);
        assert_eq!(cores[0].corpus, 4);
        assert_eq!(cores[1].corpus, 5);
        // `earlier` and `tie` are the first core's; `later`, `later-still` and `alone` the
        // second's: the counts differ, so a swapped credit shows.
        assert_eq!(cores[0].found, 2, "{cores:?}");
        assert_eq!(cores[1].found, 3, "{cores:?}");
        assert!(options.out.join("corpus/alone").is_file());
    }

    #[test]
    fn the_report_says_what_each_core_did_in_figures() {
        let report = Report {
            ended: Ended::RestartsExhausted,
            elapsed: Duration::from_secs(4),
            cores: vec![
                Core {
                    executions: 100,
                    elapsed_ms: 2000,
                    restarts: 2,
                    corpus: 9,
                    found: 4,
                    overran: true,
                    ..Core::default()
                },
                Core {
                    executions: 30,
                    elapsed_ms: 0,
                    corpus: 1,
                    found: 3,
                    ..Core::default()
                },
            ],
            corpus: 10,
            signatures: vec![String::from("sig")],
        };
        let text = render(&report);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(
            lines[0],
            "fuzz: 4 s, 2 core(s), 2 restart(s), ended: the restarts were used up"
        );
        assert_eq!(
            lines[1],
            "fuzz: core 0: still running 5 s past the time, stopped"
        );
        assert_eq!(
            lines[2],
            "fuzz: core 0: 100 execs, 50 execs/s, 2 restart(s), corpus 9 (4 found here, 5 from the other cores)"
        );
        assert!(
            lines[3].starts_with("fuzz: core 1: 30 execs, "),
            "{}",
            lines[3]
        );
        assert!(
            lines[3].ends_with("corpus 1 (3 found here, 0 from the other cores)"),
            "{}",
            lines[3]
        );
        assert_eq!(
            lines[4],
            "fuzz: 130 execs in all, corpus 10, 1 crash signature(s)"
        );
        assert_eq!(lines[5], "fuzz: crash: sig");
        assert_eq!(lines.len(), 6);
    }

    #[test]
    fn a_plateau_stops_the_run_once_and_only_when_it_is_long_enough() {
        let stop = AtomicBool::new(false);
        let plateau = Duration::from_secs(10);
        assert!(!plateau_reached(Duration::from_secs(9), plateau, &stop));
        assert!(!stop.load(Ordering::Acquire), "too soon to stop it");
        assert!(plateau_reached(plateau, plateau, &stop));
        assert!(stop.load(Ordering::Acquire));
        // Stopped already, by this or by anything else: not a plateau of this call's.
        assert!(!plateau_reached(Duration::from_secs(99), plateau, &stop));
        let other = AtomicBool::new(true);
        assert!(!plateau_reached(Duration::from_secs(99), plateau, &other));
    }

    #[test]
    fn the_crashes_a_worker_saved_are_kept_in_the_run() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let bytes = b"\x07boom";
        let name = crate::guard::name_of(bytes);
        let sidecar = serde_json::to_string(&Failure::new(
            crate::guard::Kind::Panic,
            "boom",
            Some("crates/a/src/b.rs:1:2"),
            None,
            "plant-bytes",
            bytes,
        ))
        .expect("serialises");
        let script = recording(&format!(
            "mkdir -p \"$out/crashes\"\n\
             printf '\\007boom' > \"$out/crashes/{name}\"\n\
             echo '{sidecar}' > \"$out/crashes/{name}.json\"\n\
             exit 0"
        ));
        let options = stand_in(dir.path(), &script, 30);
        let report = run(&options).expect("the run ends");
        assert_eq!(report.signatures, ["crates/a/src/b.rs:1:2: boom"]);
        assert!(options.out.join("crashes").join(&name).is_file());
        assert!(
            options
                .out
                .join("crashes")
                .join(format!("{name}.json"))
                .is_file()
        );
        assert!(
            !options.out.join("cores/0/crashes").join(&name).exists(),
            "the worker's folder is emptied"
        );
    }

    #[test]
    fn the_summary_adds_the_cores_and_keeps_the_most_edges() {
        let core = |executions, edges| Core {
            executions,
            edges,
            ..Core::default()
        };
        let report = Report {
            ended: Ended::Plateau,
            elapsed: Duration::from_millis(2500),
            cores: vec![
                Core {
                    fuzz_executions: 90,
                    fuzz_ms: 1500,
                    ..core(100, 7)
                },
                Core {
                    fuzz_executions: 40,
                    fuzz_ms: 2000,
                    ..core(50, 9)
                },
            ],
            corpus: 12,
            signatures: Vec::new(),
        };
        let value: serde_json::Value =
            serde_json::from_str(&summary_json(&report)).unwrap_or_default();
        assert_eq!(value["executions"], 150);
        assert_eq!(value["edges"], 9);
        assert_eq!(value["cores"], 2);
        assert_eq!(value["corpus"], 12);
        assert_eq!(value["seconds"], 2.5);
        // The loops alone: the cores' inputs added up, the longest core's time.
        assert_eq!(value["fuzz_executions"], 130);
        assert_eq!(value["fuzz_seconds"], 2.0);
        assert_eq!(value["ended"], "plateau");
    }
}
