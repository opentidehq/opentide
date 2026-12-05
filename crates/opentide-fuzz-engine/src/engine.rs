//! The fuzzing loop: LibAFL's core around the hooks.
//!
//! Feedback is edge coverage with hit counts (`MultiMapObserver` over every counter
//! region, `MaxMapFeedback`). A crash or a run past two seconds is an objective. The
//! mutations are CmpLog's input-to-state replacement, then havoc. The corpus is kept
//! under `--out`. The loop stops at the first objective: the in-process executor writes
//! the input to `<out>/crashes` and ends the process (#2762 restarts it).

use crate::hooks::{self, GlobalCmpLog};
use anyhow::{Context, Result, anyhow};
use arbitrary::Unstructured;
use libafl::HasNamedMetadata;
use libafl::corpus::{Corpus, InMemoryOnDiskCorpus, OnDiskCorpus};
use libafl::events::SimpleEventManager;
use libafl::executors::{ExitKind, InProcessExecutor, ShadowExecutor};
use libafl::feedback_or_fast;
use libafl::feedbacks::{CrashFeedback, MapFeedbackMetadata, MaxMapFeedback, TimeoutFeedback};
use libafl::fuzzer::{Fuzzer, StdFuzzer};
use libafl::generators::RandBytesGenerator;
use libafl::inputs::{BytesInput, HasTargetBytes};
use libafl::monitors::SimpleMonitor;
use libafl::mutators::{HavocScheduledMutator, I2SRandReplace, havoc_mutations::havoc_mutations};
use libafl::observers::{CanTrack, HitcountsIterableMapObserver, MultiMapObserver, StdCmpObserver};
use libafl::schedulers::QueueScheduler;
use libafl::stages::{ShadowTracingStage, StdMutationalStage};
use libafl::state::{HasCorpus, HasExecutions, StdState};
use libafl_bolts::ownedref::{OwnedMutSlice, OwnedRefMut};
use libafl_bolts::rands::StdRand;
use libafl_bolts::tuples::tuple_list;
use libafl_bolts::{ToSlice, current_nanos, nonzero};
use std::path::PathBuf;
use std::sync::atomic::AtomicU8;
use std::time::{Duration, Instant};

/// A target: a plain function over the fuzzer's bytes.
pub type RunFn = fn(&mut Unstructured<'_>) -> arbitrary::Result<()>;

/// A run longer than this is a timeout, and an objective like a crash.
pub const EXEC_TIMEOUT: Duration = Duration::from_secs(2);

/// The one counter a build with no instrumented module is given, so that the loop
/// still has a map to observe: a target (or a test) may bump it.
pub static STAND_IN: AtomicU8 = AtomicU8::new(0);

/// What to run.
pub struct Options {
    /// The target.
    pub run: RunFn,
    /// How long to fuzz.
    pub duration: Duration,
    /// The random seed; `None` takes the clock's.
    pub seed: Option<u64>,
    /// Where `corpus/` and `crashes/` go.
    pub out: PathBuf,
    /// Files whose contents start the corpus; with none, random bytes do.
    pub seeds: Vec<PathBuf>,
}

/// What a run did.
#[derive(Debug)]
pub struct Report {
    /// Counters the instrumentation registered (0 for the stand-in map).
    pub instrumented: usize,
    /// Inputs run.
    pub executions: u64,
    /// Inputs kept.
    pub corpus: usize,
    /// Edges covered once the initial inputs had run.
    pub start_edges: usize,
    /// Edges covered at the end.
    pub end_edges: usize,
    /// How long the loop ran.
    pub elapsed: Duration,
}

impl Report {
    /// Inputs a second.
    #[must_use]
    #[expect(clippy::cast_precision_loss, reason = "a rate for the log")]
    pub fn per_second(&self) -> f64 {
        self.executions as f64 / self.elapsed.as_secs_f64().max(f64::EPSILON)
    }
}

/// The counter regions as maps, or the stand-in when nothing is instrumented.
fn maps() -> Vec<OwnedMutSlice<'static, u8>> {
    let mut regions = hooks::regions().snapshot();
    if regions.is_empty() {
        regions.push((STAND_IN.as_ptr() as usize, 1));
    }
    regions
        .into_iter()
        .map(|(start, length)| {
            #[expect(
                unsafe_code,
                reason = "the counters are registered as addresses by the hooks"
            )]
            // SAFETY: each region is a counter array that the instrumented module (or the
            // `STAND_IN` static) owns for the whole process, and the engine builds the only
            // slice over it: the target writes through raw counters.
            let map = unsafe { OwnedMutSlice::from_raw_parts_mut(start as *mut u8, length) };
            map
        })
        .collect()
}

/// Edges with a non-zero history, from the feedback's metadata.
fn covered<S: HasNamedMetadata>(state: &S) -> usize {
    state
        .named_metadata::<MapFeedbackMetadata<u8>>("edges")
        .map_or(0, |metadata| {
            metadata
                .history_map
                .iter()
                .filter(|&&hits| hits > 0)
                .count()
        })
}

/// Fuzzes `options.run` until `options.duration` has passed.
///
/// # Errors
/// When the corpus directories cannot be made or LibAFL refuses a step.
pub fn fuzz(options: &Options) -> Result<Report> {
    let run = options.run;
    let mut harness = |input: &BytesInput| {
        let bytes = input.target_bytes();
        let _ = run(&mut Unstructured::new(bytes.to_slice()));
        ExitKind::Ok
    };

    let maps = maps();
    let instrumented = if hooks::regions().snapshot().is_empty() {
        0
    } else {
        maps.iter().map(|map| map.len()).sum()
    };
    let edges =
        HitcountsIterableMapObserver::new(MultiMapObserver::new("edges", maps)).track_indices();
    let mut feedback = MaxMapFeedback::new(&edges);
    let mut objective = feedback_or_fast!(CrashFeedback::new(), TimeoutFeedback::new());

    let lib = |error: libafl::Error| anyhow!("{error}");
    let corpus = InMemoryOnDiskCorpus::new(options.out.join("corpus")).map_err(lib)?;
    let solutions = OnDiskCorpus::new(options.out.join("crashes")).map_err(lib)?;
    let seed = options.seed.unwrap_or_else(current_nanos);
    let mut state = StdState::new(
        StdRand::with_seed(seed),
        corpus,
        solutions,
        &mut feedback,
        &mut objective,
    )
    .map_err(lib)?;
    let mut manager = SimpleEventManager::new(SimpleMonitor::new(|_line| {}));
    let mut fuzzer = StdFuzzer::new(QueueScheduler::new(), feedback, objective);
    let executor = InProcessExecutor::builder()
        .harness(&mut harness)
        .observers(tuple_list!(edges))
        .fuzzer(&mut fuzzer)
        .state(&mut state)
        .event_mgr(&mut manager)
        .timeout(EXEC_TIMEOUT)
        .build()
        .map_err(lib)?;
    let cmplog = StdCmpObserver::new("cmplog", OwnedRefMut::Owned(Box::new(GlobalCmpLog)), true);
    let mut executor = ShadowExecutor::new(executor, tuple_list!(cmplog));

    // Forced: an input that finds no new edge still starts a corpus, and the scheduler needs one.
    if options.seeds.is_empty() {
        state
            .generate_initial_inputs_forced(
                &mut fuzzer,
                &mut executor,
                &mut RandBytesGenerator::new(nonzero!(32)),
                &mut manager,
                8,
            )
            .map_err(lib)?;
    } else {
        state
            .load_initial_inputs_forced(&mut fuzzer, &mut executor, &mut manager, &options.seeds)
            .context("load the seeds")
            .map_err(|error| anyhow!("{error:#}"))?;
    }
    let start_edges = covered(&state);

    let replace = StdMutationalStage::new(HavocScheduledMutator::new(tuple_list!(
        I2SRandReplace::new()
    )));
    let havoc = StdMutationalStage::new(HavocScheduledMutator::new(havoc_mutations()));
    let mut stages = tuple_list!(ShadowTracingStage::new(), replace, havoc);
    let started = Instant::now();
    while started.elapsed() < options.duration {
        // One corpus entry through every stage, then the clock: the run ends within the
        // time the slowest entry takes, not a batch of them.
        fuzzer
            .fuzz_one(&mut stages, &mut executor, &mut state, &mut manager)
            .map_err(lib)?;
    }
    Ok(Report {
        instrumented,
        executions: *state.executions(),
        corpus: state.corpus().count(),
        start_edges,
        end_edges: covered(&state),
        elapsed: started.elapsed(),
    })
}

/// LibAFL's in-process executor is a process-wide singleton: two loops at once, as threads of
/// `cargo test` run them, trip its `crash_handler.is_null()` assertion. Every test that runs
/// [`fuzz`] holds this (nextest runs a process each, and needs no lock).
#[cfg(test)]
pub(crate) static ONE_LOOP_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::Ordering::Relaxed;

    /// Bumps the stand-in counter as often as the first byte says: a different hit-count
    /// bucket is new coverage to `MaxMapFeedback`.
    fn bump(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        let times: u8 = input.arbitrary()?;
        for _ in 0..times % 16 {
            STAND_IN.fetch_add(1, Relaxed);
        }
        Ok(())
    }

    #[test]
    fn the_loop_runs_for_its_time_on_the_stand_in_map_and_learns() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let options = Options {
            run: bump,
            duration: Duration::from_secs(1),
            seed: Some(7),
            out: out.path().to_path_buf(),
            seeds: Vec::new(),
        };
        let report = fuzz(&options).expect("the loop runs");
        // An uninstrumented test binary registers no region of its own (another test of this
        // process may have registered one, under `cargo test`).
        assert_eq!(report.instrumented, hooks::regions().counters());
        assert!(report.elapsed >= Duration::from_secs(1));
        assert!(report.executions > 100, "{report:?}");
        assert!(report.corpus >= 1, "{report:?}");
        assert!(report.end_edges >= report.start_edges, "{report:?}");
        assert!(report.per_second() > 0.0);
        assert!(out.path().join("corpus").is_dir());
        assert!(out.path().join("crashes").is_dir());
    }

    /// The 2 s timeout objective ends the process, as a crash does, so the loop cannot run it in
    /// this test's process: the test runs itself again, as a child that sets
    /// `OPENTIDE_ENGINE_TIMEOUT_CHILD`, and looks at what the child left.
    #[test]
    fn a_run_past_the_timeout_is_saved_as_an_objective_and_ends_the_process() {
        fn sleeper(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
            std::thread::sleep(EXEC_TIMEOUT * 3);
            Ok(())
        }
        const CHILD: &str = "OPENTIDE_ENGINE_TIMEOUT_CHILD";
        let me =
            "engine::tests::a_run_past_the_timeout_is_saved_as_an_objective_and_ends_the_process";
        if let Some(out) = std::env::var_os(CHILD) {
            let _ = fuzz(&Options {
                run: sleeper,
                duration: Duration::from_secs(30),
                seed: Some(1),
                out: PathBuf::from(out),
                seeds: Vec::new(),
            });
            // Not reached: the handler ends the process after saving the input.
            std::process::exit(0);
        }
        let out = tempfile::tempdir().expect("a temporary directory");
        let status = std::process::Command::new(std::env::current_exe().expect("this test binary"))
            .args(["--exact", me, "--nocapture", "--test-threads=1"])
            .env(CHILD, out.path())
            .status()
            .expect("run the child");
        assert!(
            !status.success(),
            "the child ended on the timeout: {status:?}"
        );
        let saved = std::fs::read_dir(out.path().join("crashes"))
            .expect("crashes")
            .count();
        assert!(saved >= 1, "the timed-out input is saved as an objective");
    }
}
