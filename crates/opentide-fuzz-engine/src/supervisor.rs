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
    /// Stop after this long with no new corpus entry on any core.
    pub plateau: Option<Duration>,
    /// The most restarts.
    pub max_restarts: u32,
    /// The workers' resident-set cap in megabytes (0: none).
    pub rss_limit_mb: u64,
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
    /// No new corpus entry for the plateau's length.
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
        let seconds = remaining.as_secs() + u64::from(remaining.subsec_nanos() > 0);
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
        // while no core has made a file for the length of it.
        let mut seen: HashSet<OsString> = HashSet::new();
        let mut last_new = Instant::now();
        while !handles
            .iter()
            .all(std::thread::ScopedJoinHandle::is_finished)
        {
            std::thread::sleep(Duration::from_millis(250));
            let Some(plateau) = options.plateau else {
                continue;
            };
            for index in 0..options.cores {
                for name in names(
                    &options
                        .out
                        .join("cores")
                        .join(index.to_string())
                        .join("corpus"),
                ) {
                    if seen.insert(name) {
                        last_new = Instant::now();
                    }
                }
            }
            if last_new.elapsed() >= plateau && !shared.stop.swap(true, Ordering::AcqRel) {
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
        exec sleep 1000\n";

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
