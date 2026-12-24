//! The fuzzing loop: LibAFL's core around the hooks.
//!
//! Feedback is edge coverage with hit counts (`MultiMapObserver` over every counter
//! region, `MaxMapFeedback`). A crash or a run past two seconds is an objective. The
//! mutations are CmpLog's input-to-state replacement, then havoc. The corpus is kept
//! under `--out`. The loop stops at the first objective: the in-process executor writes
//! the input to `<out>/crashes` and ends the process; `supervisor` relaunches it from the
//! on-disk corpus (#2762).
//!
//! The mutations add the language's dictionary (`TokenInsert`, `TokenReplace`), and the
//! stages a `SyncFromDiskStage` over the other cores' corpora. `guard` gives each failure
//! a signature and enforces the time and memory limits.

use crate::guard::{self, EXEC_TIMEOUT};
use crate::hooks::{self, GlobalCmpLog};
use anyhow::{Context, Result, anyhow};
use arbitrary::Unstructured;
use libafl::HasMetadata;
use libafl::HasNamedMetadata;
use libafl::corpus::{Corpus, InMemoryOnDiskCorpus, OnDiskCorpus, Testcase};
use libafl::events::SimpleEventManager;
use libafl::executors::{ExitKind, InProcessExecutor, ShadowExecutor};
use libafl::feedback_or_fast;
use libafl::feedbacks::{CrashFeedback, MapFeedbackMetadata, MaxMapFeedback, TimeoutFeedback};
use libafl::fuzzer::{Fuzzer, HasScheduler, StdFuzzer};
use libafl::generators::RandBytesGenerator;
use libafl::inputs::{BytesInput, HasTargetBytes, Input};
use libafl::monitors::SimpleMonitor;
use libafl::mutators::{
    HavocScheduledMutator, I2SRandReplace, Tokens, havoc_mutations::havoc_mutations,
    tokens_mutations,
};
use libafl::observers::{CanTrack, HitcountsIterableMapObserver, MultiMapObserver, StdCmpObserver};
use libafl::schedulers::{QueueScheduler, Scheduler};
use libafl::stages::{ShadowTracingStage, StdMutationalStage, SyncFromDiskStage};
use libafl::state::{HasCorpus, HasExecutions, StdState};
use libafl_bolts::ownedref::{OwnedMutSlice, OwnedRefMut};
use libafl_bolts::rands::StdRand;
use libafl_bolts::tuples::{Merge, tuple_list};
use libafl_bolts::{ToSlice, current_nanos, nonzero};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};
use std::time::{Duration, Instant};

/// What tells the time: [`Instant::now`] in a run, a test's own clock. Every instant and every
/// span the loop measures (its deadline, the stats' interval, the report's times) comes from it.
pub type Clock = fn() -> Instant;

/// The time from *then* to what *clock* says now (zero if it says earlier).
fn since(clock: Clock, then: Instant) -> Duration {
    clock().saturating_duration_since(then)
}

/// A target: a plain function over the fuzzer's bytes.
pub type RunFn = fn(&mut Unstructured<'_>) -> arbitrary::Result<()>;

/// The counters a build with no instrumented module is given, so that the loop still has a map
/// to observe: a target (or a test) may bump them. 256, one for each byte value, so that the
/// planted targets' inputs have edges of their own.
pub static STAND_IN: [AtomicU8; 256] = [const { AtomicU8::new(0) }; 256];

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
    /// Files and folders whose contents start the corpus; with none (and no corpus left by
    /// an earlier run in `out`), random bytes do.
    pub seeds: Vec<PathBuf>,
    /// The other cores' corpus folders, whose new entries this run takes in.
    pub sync: Vec<PathBuf>,
    /// The dictionary: what `TokenInsert` and `TokenReplace` put into inputs.
    pub tokens: Vec<Vec<u8>>,
    /// The target's name, for the signature of a failure.
    pub name: String,
    /// The resident-set cap in megabytes (0: none).
    pub rss_limit_mb: u64,
    /// The CPU time one run may use ([`EXEC_TIMEOUT`] unless a test shortens it; ten times it
    /// on the wall clock, [`guard::wall_limit`]).
    pub timeout: Duration,
    /// Leave out of the observer the counters no input touches (see [`fuzz`]).
    pub prune: bool,
    /// The size of the pieces the counters are pruned in.
    pub chunk: usize,
    /// How many inputs a pruned round runs before the counters are looked at again.
    pub recheck_execs: u64,
    /// The entries one comparison site may put in the comparison log (0: no bound).
    pub cmp_per_site: u8,
    /// Whether comparisons are logged for CmpLog's input-to-state replacement (on by default).
    pub cmplog: bool,
    /// What tells the time ([`Instant::now`] unless a test drives it).
    pub clock: Clock,
}

/// The pieces counters are pruned in, unless told otherwise.
pub const DEFAULT_CHUNK: usize = 256;

/// The inputs a pruned round runs before every counter is observed again.
pub const DEFAULT_RECHECK_EXECS: u64 = 100_000;

impl Options {
    /// The options of a run of `run` for `duration` into `out`, with the defaults of the rest.
    #[must_use]
    pub fn new(run: RunFn, duration: Duration, out: PathBuf) -> Self {
        Self {
            run,
            duration,
            seed: None,
            out,
            seeds: Vec::new(),
            sync: Vec::new(),
            tokens: Vec::new(),
            name: String::from("target"),
            rss_limit_mb: guard::DEFAULT_RSS_LIMIT_MB,
            timeout: EXEC_TIMEOUT,
            prune: true,
            chunk: DEFAULT_CHUNK,
            recheck_execs: DEFAULT_RECHECK_EXECS,
            cmp_per_site: hooks::DEFAULT_PER_SITE,
            cmplog: true,
            clock: Instant::now,
        }
    }
}

/// What a run did.
#[derive(Debug, Clone)]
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
    /// Inputs the fuzzing loops ran: `executions` less what loading the corpus ran.
    pub loop_executions: u64,
    /// Time the fuzzing loops took: `elapsed` less the seeds' and the corpus's load.
    pub loop_elapsed: Duration,
    /// Counters the last round observed (all of `instrumented` unless pruned).
    pub observed: usize,
}

impl Report {
    /// Inputs a second.
    #[must_use]
    #[expect(clippy::cast_precision_loss, reason = "a rate for the log")]
    pub fn per_second(&self) -> f64 {
        self.executions as f64 / self.elapsed.as_secs_f64().max(f64::EPSILON)
    }
}

/// The counter regions: `(address, length)`, or the stand-in when nothing is instrumented.
pub fn regions() -> Vec<(usize, usize)> {
    let mut regions = hooks::regions().snapshot();
    if regions.is_empty() {
        regions.push((STAND_IN.as_ptr() as usize, STAND_IN.len()));
    }
    regions
}

/// The counter regions as maps.
pub fn maps() -> Vec<OwnedMutSlice<'static, u8>> {
    maps_of(&regions())
}

/// `regions` as maps.
fn maps_of(regions: &[(usize, usize)]) -> Vec<OwnedMutSlice<'static, u8>> {
    regions
        .iter()
        .map(|&(start, length)| {
            #[expect(
                unsafe_code,
                reason = "the counters are registered as addresses by the hooks"
            )]
            // SAFETY: each region, and each piece of one, is part of a counter array that the
            // instrumented module (or the `STAND_IN` static) owns for the whole process, and the
            // engine builds the only slice over it: the target writes through raw counters.
            let map = unsafe { OwnedMutSlice::from_raw_parts_mut(start as *mut u8, length) };
            map
        })
        .collect()
}

/// `regions` cut into pieces of at most `size` counters.
fn chunks(regions: &[(usize, usize)], size: usize) -> Vec<(usize, usize)> {
    let size = size.max(1);
    let mut pieces = Vec::new();
    for &(start, length) in regions {
        let mut at = 0;
        while at < length {
            let len = size.min(length - at);
            pieces.push((start + at, len));
            at += len;
        }
    }
    pieces
}

/// The counters of `regions` that no piece of `observed` covers, as `(address, length)` runs.
fn gaps(regions: &[(usize, usize)], observed: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut covered = observed.to_vec();
    covered.sort_unstable();
    let mut out = Vec::new();
    for &(start, length) in regions {
        let end = start + length;
        let mut at = start;
        for &(from, len) in covered
            .iter()
            .filter(|&&(from, len)| from < end && from + len > start)
        {
            if from > at {
                out.push((at, from - at));
            }
            at = at.max(from + len);
        }
        if at < end {
            out.push((at, end - at));
        }
    }
    out
}

/// Whether the target hit any counter of `pieces`, which no observer reads, since they were last
/// cleared; the ones it hit are cleared. One OR over each run: far cheaper than observing the
/// counters, which resets, classifies and compares each one.
fn take_hits(pieces: &[(usize, usize)]) -> bool {
    let mut hit = false;
    for &(start, length) in pieces {
        #[expect(
            unsafe_code,
            reason = "the counters are registered as addresses by the hooks"
        )]
        // SAFETY: each run lies in a counter array that an instrumented module (or the `STAND_IN`
        // static) owns for the whole process; the observer's maps cover the pieces this run is
        // not part of (`gaps`), and the target has returned, so nothing else reads or writes it.
        let counters = unsafe { std::slice::from_raw_parts_mut(start as *mut u8, length) };
        if counters.iter().fold(0u8, |any, &counter| any | counter) != 0 {
            counters.fill(0);
            hit = true;
        }
    }
    hit
}

/// Writes `input` into the corpus folder under the name LibAFL gives it, so that the scan which
/// loads the folder next finds it, and keeping it there writes no second file.
fn keep_in_corpus(dir: &Path, input: &BytesInput) {
    let name = input.generate_name(None);
    let partial = dir.join(format!("{name}.partial"));
    if std::fs::write(&partial, input.target_bytes().to_slice()).is_ok() {
        let _ = std::fs::rename(&partial, dir.join(name));
    }
}

/// The pieces of `pieces` that some input touched: those with a non-zero counter in the
/// feedback's history (laid out in the order of the observer's maps, which is `pieces`').
fn touched<S: HasNamedMetadata>(state: &S, pieces: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let Ok(metadata) = state.named_metadata::<MapFeedbackMetadata<u8>>("edges") else {
        return pieces.to_vec();
    };
    let mut kept = Vec::new();
    let mut at = 0;
    for &(start, length) in pieces {
        let hit = metadata
            .history_map
            .get(at..)
            .is_some_and(|rest| rest.iter().take(length).any(|&hits| hits > 0));
        if hit {
            kept.push((start, length));
        }
        at += length;
    }
    kept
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

/// Whether `error` is a file that was there when listed and gone when read: another core's
/// corpus is written while this one syncs from it.
fn is_vanished_file(error: &libafl::Error) -> bool {
    matches!(error, libafl::Error::OsError(io, _, _) if io.kind() == std::io::ErrorKind::NotFound)
}

/// Whether the loop writes `stats.json` now, `since` being the time since it last did (`None`:
/// it has not).
fn stats_due(since: Option<Duration>) -> bool {
    since.is_none_or(|elapsed| elapsed >= STATS_EVERY)
}

/// Whether the run takes in other cores' entries.
fn is_syncing(options: &Options) -> bool {
    !options.sync.is_empty()
}

/// The input of a peer's corpus file, unless this core's corpus (`own`) has it: a file's name is
/// its content's hash. Every core starts from the same merged corpus, and a round's first sync
/// lists every file of every peer: running those again took three times as long as the load, all
/// inside the first `fuzz_one`, so that a slow target with a large corpus never fuzzed.
fn peer_input(own: &Path, path: &Path) -> Result<BytesInput, libafl::Error> {
    if path.file_name().is_some_and(|name| own.join(name).exists()) {
        return Err(libafl::Error::invalid_input("this core has it"));
    }
    BytesInput::from_file(path)
}

/// How many vanished files in a row the loop goes on after.
const MOST_VANISHED: u32 = 50;

/// The count of vanished files in a row after `error` when the loop goes on (a core that syncs
/// lost a file it had listed, and has not lost `MOST_VANISHED` in a row), or `None` when `error`
/// ends the loop, `vanished` being the count before it.
fn tolerate(error: &libafl::Error, syncing: bool, vanished: u32) -> Option<u32> {
    (is_vanished_file(error) && syncing && vanished < MOST_VANISHED).then(|| vanished + 1)
}

/// How often the stage that takes in the other cores' entries looks.
const SYNC_EVERY: Duration = Duration::from_secs(3);

/// How often the loop writes `stats.json`.
const STATS_EVERY: Duration = Duration::from_millis(250);

/// What `<out>/stats.json` holds: the figures of the run so far, for the supervisor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stats {
    /// Inputs run.
    pub executions: u64,
    /// Milliseconds the loop has run.
    pub elapsed_ms: u64,
    /// Inputs kept.
    pub corpus: usize,
    /// Edges covered.
    pub edges: usize,
    /// Inputs the fuzzing loop ran, the load of the corpus left out.
    #[serde(default)]
    pub fuzz_executions: u64,
    /// Milliseconds of fuzzing, the load of the corpus left out.
    #[serde(default)]
    pub fuzz_ms: u64,
}

/// Inputs the target ran: LibAFL's count less those the harness let go by past the deadline.
fn executed<S: HasExecutions>(state: &S, skipped: &AtomicU64) -> u64 {
    (*state.executions()).saturating_sub(skipped.load(Ordering::Relaxed))
}

/// Writes `<out>/stats.json`, atomically; a failure only costs the figures.
fn write_stats<S: HasCorpus<BytesInput> + HasExecutions + HasNamedMetadata>(
    out: &Path,
    state: &S,
    before: u64,
    elapsed: Duration,
    skipped: &AtomicU64,
    fuzz: (u64, Duration),
) {
    let figures = Stats {
        executions: before + executed(state, skipped),
        elapsed_ms: u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX),
        corpus: state.corpus().count(),
        edges: covered(state),
        fuzz_executions: fuzz.0,
        fuzz_ms: u64::try_from(fuzz.1.as_millis()).unwrap_or(u64::MAX),
    };
    if let Ok(text) = serde_json::to_string(&figures) {
        let partial = out.join("stats.partial");
        if std::fs::write(&partial, text).is_ok() {
            let _ = std::fs::rename(&partial, out.join("stats.json"));
        }
    }
}

/// Removes the half-written files a killed process can leave in `dir`: `*.partial` (our own
/// atomic writes) and `*.tmp`. A rename that never came leaves nothing a later run reads, but it
/// is clutter the corpus tools would list.
fn remove_unfinished_writes(dir: &Path) {
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let path = entry.path();
        let unfinished = path
            .extension()
            .is_some_and(|extension| extension == "partial" || extension == "tmp");
        if unfinished && path.is_file() {
            let _ = std::fs::remove_file(path);
        }
    }
}

/// Reads `<out>/stats.json`.
#[must_use]
pub fn read_stats(out: &Path) -> Option<Stats> {
    serde_json::from_slice(&std::fs::read(out.join("stats.json")).ok()?).ok()
}

/// The folders and files the corpus starts from: what an earlier process left in `out`'s corpus
/// folder, then the seeds that exist.
fn initial_inputs(options: &Options, with_seeds: bool) -> Vec<PathBuf> {
    let own = options.out.join("corpus");
    let mut initial = Vec::new();
    let has_entries = std::fs::read_dir(&own).is_ok_and(|mut entries| {
        entries.any(|entry| {
            entry.is_ok_and(|entry| !entry.file_name().to_string_lossy().starts_with('.'))
        })
    });
    if has_entries {
        initial.push(own);
    }
    if with_seeds || initial.is_empty() {
        initial.extend(options.seeds.iter().filter(|path| path.exists()).cloned());
    }
    initial
}

/// Takes `carry`'s entries into the corpus without running them, and tells the feedback what
/// the run that loaded them saw.
///
/// Entries added this way carry no `MapIndexesMetadata` (the edges each one touched): only
/// a scheduler that reads it (a minimising or weighted one) would miss it, and `QueueScheduler`
/// does not. Saving an entry again under its hash name writes no second file: LibAFL keeps a
/// counter in a hidden lock file and writes the content once.
fn take_in<F, S, Sc>(
    fuzzer: &mut impl HasScheduler<F, S, Scheduler = Sc>,
    state: &mut S,
    carry: &Carry,
) -> Result<(), libafl::Error>
where
    S: HasCorpus<BytesInput> + HasNamedMetadata,
    Sc: Scheduler<BytesInput, S>,
{
    // The feedback adds this metadata when the state is made: its absence is a bug, and an
    // unprimed history would count every carried entry as new coverage.
    let metadata = state.named_metadata_mut::<MapFeedbackMetadata<u8>>("edges")?;
    // LibAFL leaves the map empty and sizes it at the first input it judges.
    metadata.history_map.clear();
    metadata.history_map.extend_from_slice(&carry.history);
    metadata.num_covered_map_indexes = metadata.history_map.iter().filter(|&&h| h > 0).count();
    for input in &carry.inputs {
        let id = state.corpus_mut().add(Testcase::new(input.clone()))?;
        fuzzer.scheduler_mut().on_add(state, id)?;
    }
    Ok(())
}

/// The corpus's inputs, in order.
fn corpus_inputs<S: HasCorpus<BytesInput>>(state: &S) -> Result<Vec<BytesInput>, libafl::Error> {
    let corpus = state.corpus();
    let mut inputs = Vec::with_capacity(corpus.count());
    let mut next = corpus.first();
    while let Some(id) = next {
        inputs.push(corpus.cloned_input_for_id(id)?);
        next = corpus.next(id);
    }
    Ok(inputs)
}

/// The feedback's history map, or empty when it has none.
fn history<S: HasNamedMetadata>(state: &S) -> Vec<u8> {
    state
        .named_metadata::<MapFeedbackMetadata<u8>>("edges")
        .map_or_else(|_| Vec::new(), |metadata| metadata.history_map.clone())
}

/// `history` (laid out over `pieces`) cut to the `keep` pieces, a subsequence of them.
fn project(history: &[u8], pieces: &[(usize, usize)], keep: &[(usize, usize)]) -> Vec<u8> {
    let mut cut = Vec::new();
    let mut at = 0;
    let mut wanted = keep.iter().peekable();
    for piece in pieces {
        if wanted.peek().is_some_and(|next| *next == piece) {
            wanted.next();
            let end = (at + piece.1).min(history.len());
            cut.extend_from_slice(history.get(at..end).unwrap_or_default());
        }
        at += piece.1;
    }
    cut
}

/// What one round is to do.
struct Plan<'a> {
    /// The counters it observes.
    observed: &'a [(usize, usize)],
    /// When its loop ends (`None`: a scan, which only loads the corpus). An instant of the run,
    /// not a length counted from the end of the load: a slow load cannot push it back.
    until: Option<Instant>,
    /// When the run's time is up. Past it, the harness stops running the target, so that the
    /// load and the stages, which `fuzz_one` runs for as long as they take, end at once.
    hard: Instant,
    /// The most inputs it runs, the load included.
    max_execs: Option<u64>,
    /// Whether the seeds start it (the first round) or only the corpus a round left.
    with_seeds: bool,
    /// Inputs earlier rounds ran, for `stats.json`.
    before: u64,
    /// When the process began fuzzing, for `stats.json`.
    began: Instant,
    /// Inputs and time the earlier rounds' fuzzing loops took, for `stats.json`.
    fuzz_before: (u64, Duration),
    /// What the scan before this round loaded, so that it loads nothing again: the corpus is
    /// taken in without running it (#2973).
    carry: Option<Carry>,
}

/// A loaded corpus, handed from a scan to the round that fuzzes after it.
struct Carry {
    /// The corpus entries, in the order the scan kept them.
    inputs: Vec<BytesInput>,
    /// What the scan's feedback knew of the counters the next round observes (a cut of its
    /// history map): without it every carried entry would count as new again.
    history: Vec<u8>,
}

/// What one round did.
struct Round {
    report: Report,
    /// The pieces of the observed counters some input touched.
    touched: Vec<(usize, usize)>,
    /// The corpus at the end of the round and the feedback's history over the observed counters.
    loaded: Carry,
}

/// Loads the corpus under `plan.observed` and fuzzes until `plan.until`.
#[expect(
    clippy::too_many_lines,
    reason = "one LibAFL set-up, whose types are named where they are made"
)]
fn round(options: &Options, plan: &Plan<'_>) -> Result<Round> {
    let run = options.run;
    // Inputs the harness let go by after the deadline: they are not executions.
    let skipped = AtomicU64::new(0);
    let hard = plan.hard;
    let now = options.clock;
    // The counters this round does not observe, and whether an input has hit one. A pruned round
    // observes only the pieces the corpus touched: an input that reaches code outside them would
    // show no new edge, and the entry would be lost for good (`magic` is solved on a layout where
    // its branch shares a piece with code the seed touched, and never on one where it does not).
    // The input is kept and the round ends, so that the scan after it loads it over every counter.
    let unobserved = gaps(&regions(), plan.observed);
    let reached = AtomicBool::new(false);
    let corpus_dir = options.out.join("corpus");
    let mut harness = |input: &BytesInput| {
        // One clock read (tens of nanoseconds) for each input, so that a target taking 100 ms
        // overruns by one input, not by the stages' batch of them.
        if now() >= hard {
            skipped.fetch_add(1, Ordering::Relaxed);
            return ExitKind::Ok;
        }
        let bytes = input.target_bytes();
        let bytes = bytes.to_slice();
        guard::enter(bytes);
        let _ = run(&mut Unstructured::new(bytes));
        guard::leave();
        hooks::stop_log();
        if !unobserved.is_empty() && take_hits(&unobserved) {
            keep_in_corpus(&corpus_dir, input);
            reached.store(true, Ordering::Relaxed);
        }
        ExitKind::Ok
    };

    let maps = maps_of(plan.observed);
    let observed: usize = maps.iter().map(|map| map.len()).sum();
    let instrumented = if hooks::regions().snapshot().is_empty() {
        0
    } else {
        observed
    };
    let edges =
        HitcountsIterableMapObserver::new(MultiMapObserver::new("edges", maps)).track_indices();
    let mut feedback = MaxMapFeedback::new(&edges);
    let mut objective = feedback_or_fast!(CrashFeedback::new(), TimeoutFeedback::new());

    let lib = |error: libafl::Error| anyhow!("{error}");
    let corpus = InMemoryOnDiskCorpus::no_meta(options.out.join("corpus")).map_err(lib)?;
    let solutions = OnDiskCorpus::no_meta(options.out.join("crashes")).map_err(lib)?;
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
        // The monitor of `guard` ends a run past its CPU time or its wall clock with its
        // signature; this wall-clock timer is the backstop for a run it cannot reach.
        .timeout(guard::backstop(options.timeout))
        .build()
        .map_err(lib)?;
    let cmplog = StdCmpObserver::new("cmplog", OwnedRefMut::Owned(Box::new(GlobalCmpLog)), true);
    let mut executor = ShadowExecutor::new(executor, tuple_list!(cmplog));

    if !options.tokens.is_empty() {
        state.add_metadata(Tokens::from(options.tokens.iter()));
    }

    // What an earlier process left in the corpus folder starts this one (LibAFL keeps a counter
    // for a name it saves again, and writes it once, so loading from the folder it saves to
    // makes no copies), then the seeds that are there.
    if let Some(carry) = &plan.carry {
        // The scan already ran these: take them in with what it saw, and run nothing.
        take_in(&mut fuzzer, &mut state, carry).map_err(lib)?;
    } else {
        let initial = initial_inputs(options, plan.with_seeds);
        // Forced: an input that finds no new edge still starts a corpus, and the scheduler
        // needs one.
        if initial.is_empty() {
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
                .load_initial_inputs_forced(&mut fuzzer, &mut executor, &mut manager, &initial)
                .context("load the seeds")
                .map_err(|error| anyhow!("{error:#}"))?;
        }
    }
    let start_edges = covered(&state);

    let replace = StdMutationalStage::new(HavocScheduledMutator::new(tuple_list!(
        I2SRandReplace::new()
    )));
    // Dictionary tokens join the havoc mutations; with an empty dictionary they skip.
    let havoc = StdMutationalStage::new(HavocScheduledMutator::new(
        havoc_mutations().merge(tokens_mutations()),
    ));
    let own = corpus_dir.clone();
    let sync = SyncFromDiskStage::new(
        options.sync.clone(),
        move |_: &mut _, _: &mut _, path: &Path| peer_input(&own, path),
        SYNC_EVERY,
        "peers",
    );
    let mut stages = tuple_list!(ShadowTracingStage::new(), sync, replace, havoc);
    let started = now();
    let loaded = executed(&state, &skipped);
    let loop_figures = |state: &_| {
        (
            plan.fuzz_before.0 + executed(state, &skipped) - loaded,
            plan.fuzz_before.1 + since(now, started),
        )
    };
    let mut written = None::<Instant>;
    let mut vanished = 0u32;
    while plan.until.is_some_and(|until| now() < until)
        && !reached.load(Ordering::Relaxed)
        && plan
            .max_execs
            .is_none_or(|most| executed(&state, &skipped) < most)
    {
        if stats_due(written.map(|at| since(now, at))) {
            write_stats(
                &options.out,
                &state,
                plan.before,
                since(now, plan.began),
                &skipped,
                loop_figures(&state),
            );
            written = Some(now());
        }
        // One corpus entry through every stage, then the clock: the run ends within the
        // time the slowest entry takes, not a batch of them.
        match fuzzer.fuzz_one(&mut stages, &mut executor, &mut state, &mut manager) {
            Ok(_) => vanished = 0,
            // The sync stage lists another core's corpus while that core writes into it: a
            // file it listed is renamed before it is read. The stage goes on at its next turn.
            Err(error) => match tolerate(&error, is_syncing(options), vanished) {
                Some(count) => vanished = count,
                None => return Err(lib(error)),
            },
        }
    }
    write_stats(
        &options.out,
        &state,
        plan.before,
        since(now, plan.began),
        &skipped,
        loop_figures(&state),
    );
    let mut summary = report(
        &state,
        &skipped,
        instrumented,
        start_edges,
        since(now, started),
        observed,
    );
    summary.loop_executions = executed(&state, &skipped) - loaded;
    summary.loop_elapsed = since(now, started);
    Ok(Round {
        report: summary,
        touched: touched(&state, plan.observed),
        loaded: Carry {
            inputs: corpus_inputs(&state).map_err(lib)?,
            history: history(&state),
        },
    })
}

/// Fuzzes `options.run` until `options.duration` has passed.
///
/// Every input costs time in proportion to the counters observed (about 0.67 ns each: the
/// observer resets them, classifies the hit counts and the feedback scans them), and one binary
/// carries the counters of every target. With `options.prune`, a **scan** round loads the corpus
/// over every counter, in pieces of `options.chunk`; the rounds that fuzz then observe only the
/// pieces some input touched, and after `options.recheck_execs` inputs the next scan looks at
/// every counter again, so code that became reachable is not left out for good. The corpus is on
/// disk and the scan loads it, running every entry once; the round that fuzzes after it builds a
/// new observer (LibAFL fixes its maps when the executor is built) and takes the scan's entries in
/// without running them, with the feedback history the scan gathered, cut to the observed pieces
/// (#2973). The time is the run's: it counts from the start of
/// the first load, and past it the harness runs no more inputs, so that a slow load or one slow
/// entry through the stages overruns by at most the input in flight.
///
/// # Errors
/// When the corpus directories cannot be made or LibAFL refuses a step.
#[expect(
    clippy::too_many_lines,
    reason = "one loop of scans and fuzzing rounds, whose running figures are locals"
)]
pub fn fuzz(options: &Options) -> Result<Report> {
    guard::install(guard::Config {
        target: options.name.clone(),
        sink: guard::Sink::Beside(options.out.join("crashes")),
        rss_limit_mb: options.rss_limit_mb,
        timeout: options.timeout,
    })
    .context("start the monitor")?;
    hooks::set_per_site(options.cmp_per_site);
    hooks::set_cmplog(options.cmplog);
    // Off until the tracing stage's first run, whatever ran in this process before.
    hooks::stop_log();
    for dir in [
        options.out.clone(),
        options.out.join("corpus"),
        options.out.join("crashes"),
    ] {
        remove_unfinished_writes(&dir);
    }
    let now = options.clock;
    let began = now();
    let hard = began + options.duration;
    let all = regions();
    if !options.prune {
        let plan = Plan {
            observed: &all,
            until: Some(hard),
            hard,
            max_execs: None,
            with_seeds: true,
            before: 0,
            began,
            fuzz_before: (0, Duration::ZERO),
            carry: None,
        };
        return Ok(round(options, &plan)?.report);
    }
    let pieces = chunks(&all, options.chunk);
    let mut before = 0;
    let mut first = true;
    let mut start_edges = 0;
    let mut fuzz_executions = 0;
    let mut fuzz_time = Duration::ZERO;
    // The report of the last round that fuzzed.
    let mut last = None::<Report>;
    loop {
        let scan = Plan {
            observed: &pieces,
            until: None,
            hard,
            max_execs: None,
            with_seeds: first,
            before,
            began,
            fuzz_before: (fuzz_executions, fuzz_time),
            carry: None,
        };
        let scanned = round(options, &scan)?;
        if first {
            start_edges = scanned.report.start_edges;
            first = false;
        }
        before += scanned.report.executions;
        if since(now, began) >= options.duration
            && let Some(last) = last.take()
        {
            // The time ran out inside this scan: the harness let every input go by, so it saw
            // no edge, and a round built on it would report none. The round before it did
            // the fuzzing.
            return Ok(whole_run(
                last,
                (before, start_edges),
                (fuzz_executions, fuzz_time),
                since(now, began),
            ));
        }
        let keep = if scanned.touched.is_empty() {
            pieces.clone()
        } else {
            scanned.touched
        };
        let carry = Carry {
            history: project(&scanned.loaded.history, &pieces, &keep),
            inputs: scanned.loaded.inputs,
        };
        let fuzzing = Plan {
            observed: &keep,
            until: Some(hard),
            hard,
            max_execs: Some(options.recheck_execs),
            with_seeds: false,
            before,
            began,
            fuzz_before: (fuzz_executions, fuzz_time),
            carry: Some(carry),
        };
        let done = round(options, &fuzzing)?;
        before += done.report.executions;
        fuzz_executions += done.report.loop_executions;
        fuzz_time += done.report.loop_elapsed;
        last = Some(done.report.clone());
        if since(now, began) >= options.duration {
            return Ok(whole_run(
                done.report,
                (before, start_edges),
                (fuzz_executions, fuzz_time),
                since(now, began),
            ));
        }
    }
}

/// `report`, a round's, with the figures of the whole run: inputs, edges at the start, time and
/// the fuzzing loops' inputs and time.
fn whole_run(
    mut report: Report,
    (executions, start_edges): (u64, usize),
    (loop_executions, loop_elapsed): (u64, Duration),
    elapsed: Duration,
) -> Report {
    report.executions = executions;
    report.start_edges = start_edges;
    report.elapsed = elapsed;
    report.loop_executions = loop_executions;
    report.loop_elapsed = loop_elapsed;
    report
}

/// What a run did, from its state at the end.
fn report<S: HasCorpus<BytesInput> + HasExecutions + HasNamedMetadata>(
    state: &S,
    skipped: &AtomicU64,
    instrumented: usize,
    start_edges: usize,
    elapsed: Duration,
    observed: usize,
) -> Report {
    Report {
        instrumented,
        executions: executed(state, skipped),
        corpus: state.corpus().count(),
        start_edges,
        end_edges: covered(state),
        elapsed,
        loop_executions: 0,
        loop_elapsed: Duration::ZERO,
        observed,
    }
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

    /// The executions, the ones whose comparisons were logged, and the ones of those that began
    /// with a log that was not empty.
    static COMPARED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    static LOGGED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    static DIRTY_STARTS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    /// Compares twice, and notes whether that was logged and whether the log held anything before.
    fn logs_two(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        let before = hooks::log_len();
        hooks::log_comparison(1, 2);
        hooks::log_comparison(3, 4);
        COMPARED.fetch_add(1, Relaxed);
        if hooks::log_len() != before {
            LOGGED.fetch_add(1, Relaxed);
            if before != 0 {
                DIRTY_STARTS.fetch_add(1, Relaxed);
            }
        }
        Ok(())
    }

    /// Only the tracing stage's run of an entry is logged, from an empty log: every other run
    /// would pay for a log nobody reads, which took large inputs past the time limit (#4664).
    #[test]
    fn only_a_traced_execution_is_logged_and_from_an_empty_log() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let mut options = Options::new(logs_two, Duration::from_millis(500), out.path().join("a"));
        options.seed = Some(2);
        options.cmp_per_site = 0;
        for count in [&COMPARED, &LOGGED, &DIRTY_STARTS] {
            count.store(0, Relaxed);
        }
        let traced = hooks::fill().0;
        let report = fuzz(&options).expect("the loop runs");
        let traced = usize::try_from(hooks::fill().0 - traced).expect("a small count");
        let (runs, logged) = (COMPARED.load(Relaxed), LOGGED.load(Relaxed));
        assert!(report.executions > 5 && logged > 0, "{report:?}");
        assert!(
            logged <= traced && traced < runs,
            "{logged} of {runs} executions were logged, and {traced} traced"
        );
        assert_eq!(
            DIRTY_STARTS.load(Relaxed),
            0,
            "a log began with the entries of an earlier execution"
        );
    }

    #[test]
    fn counters_are_cut_into_pieces_and_the_touched_ones_found() {
        let pieces = chunks(&[(1000, 5), (2000, 2)], 2);
        assert_eq!(pieces, [(1000, 2), (1002, 2), (1004, 1), (2000, 2)]);
        assert_eq!(
            chunks(&[(0, 3)], 0),
            [(0, 1), (1, 1), (2, 1)],
            "a size of 0 is 1"
        );
        assert!(chunks(&[], 4).is_empty());
    }

    /// Counts bytes below 16 only: one piece of a 16-counter cut is ever touched.
    fn low(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
        for byte in bytes {
            STAND_IN[usize::from(byte % 16)].fetch_add(1, Relaxed);
        }
        Ok(())
    }

    #[test]
    fn pruning_observes_only_the_pieces_an_input_touched_and_rechecks() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let mut options = Options::new(low, Duration::from_secs(2), out.path().join("a"));
        options.seed = Some(3);
        options.chunk = 16;
        options.recheck_execs = 300;
        let pruned = fuzz(&options).expect("the loop runs");
        // 256 stand-in counters in 16 pieces, of which only the first is touched.
        assert_eq!(pruned.observed, 16, "{pruned:?}");
        assert!(
            pruned.executions > 300,
            "more than one round ran: {pruned:?}"
        );
        options.prune = false;
        options.out = out.path().join("b");
        let whole = fuzz(&options).expect("the loop runs");
        assert_eq!(whole.observed, 256, "{whole:?}");
    }

    #[test]
    fn the_counters_no_piece_covers_are_the_gaps() {
        assert_eq!(
            gaps(&[(100, 10)], &[(102, 3), (106, 2)]),
            [(100, 2), (105, 1), (108, 2)]
        );
        assert_eq!(gaps(&[(100, 10), (200, 4)], &[(100, 10)]), [(200, 4)]);
        assert_eq!(gaps(&[(100, 10)], &[]), [(100, 10)]);
        assert!(gaps(&[(100, 10)], &[(100, 10)]).is_empty());
        assert!(gaps(&[], &[(100, 10)]).is_empty());
    }

    /// Pieces that meet leave no gap between them, and no empty one.
    #[test]
    fn pieces_that_meet_leave_no_gap() {
        assert!(gaps(&[(100, 10)], &[(100, 4), (104, 6)]).is_empty());
        assert_eq!(gaps(&[(100, 10)], &[(100, 4), (106, 4)]), [(104, 2)]);
    }

    #[test]
    fn a_piece_that_does_not_reach_a_region_leaves_all_of_it_a_gap() {
        // After the region (a run that starts past its end must not cut a gap out of it).
        assert_eq!(gaps(&[(100, 10)], &[(200, 5)]), [(100, 10)]);
        // Before the region.
        assert_eq!(gaps(&[(100, 10)], &[(10, 5)]), [(100, 10)]);
    }

    #[test]
    fn a_piece_that_spans_a_region_covers_all_of_it() {
        // It starts at 0 and is 200 long: it covers 100..110 whatever the product of the two.
        assert!(gaps(&[(100, 10)], &[(0, 200)]).is_empty());
        assert_eq!(gaps(&[(100, 10)], &[(95, 10)]), [(105, 5)]);
    }

    #[test]
    fn a_hit_on_an_unobserved_counter_is_taken_once() {
        static LOCAL: [AtomicU8; 8] = [const { AtomicU8::new(0) }; 8];
        let runs = [(LOCAL.as_ptr() as usize, 8)];
        assert!(!take_hits(&runs));
        LOCAL[5].store(3, Relaxed);
        assert!(take_hits(&runs));
        assert_eq!(LOCAL[5].load(Relaxed), 0, "the hit is cleared");
        assert!(!take_hits(&runs), "and counted once");
    }

    #[test]
    fn two_equal_hits_in_a_run_are_still_a_hit() {
        static LOCAL: [AtomicU8; 4] = [const { AtomicU8::new(0) }; 4];
        let runs = [(LOCAL.as_ptr() as usize, 4)];
        // The same count twice: their exclusive or is 0, their union is not.
        LOCAL[1].store(1, Relaxed);
        LOCAL[2].store(1, Relaxed);
        assert!(take_hits(&runs));
        assert_eq!(LOCAL[1].load(Relaxed), 0);
        assert_eq!(LOCAL[2].load(Relaxed), 0);
        // A hit in the second of two runs counts, the first being quiet.
        static OTHER: [AtomicU8; 2] = [const { AtomicU8::new(0) }; 2];
        let two = [(LOCAL.as_ptr() as usize, 4), (OTHER.as_ptr() as usize, 2)];
        OTHER[1].store(9, Relaxed);
        assert!(take_hits(&two));
        assert_eq!(OTHER[1].load(Relaxed), 0);
    }

    #[test]
    fn a_carried_history_counts_the_counters_it_hit_and_no_others() {
        static LOCAL: [AtomicU8; 4] = [const { AtomicU8::new(0) }; 4];
        let maps = maps_of(&[(LOCAL.as_ptr() as usize, 4)]);
        let edges =
            HitcountsIterableMapObserver::new(MultiMapObserver::new("edges", maps)).track_indices();
        let mut feedback = MaxMapFeedback::new(&edges);
        let mut objective = feedback_or_fast!(CrashFeedback::new(), TimeoutFeedback::new());
        let mut state = StdState::new(
            StdRand::with_seed(1),
            libafl::corpus::InMemoryCorpus::<BytesInput>::new(),
            libafl::corpus::InMemoryCorpus::<BytesInput>::new(),
            &mut feedback,
            &mut objective,
        )
        .expect("a state");
        let mut fuzzer = StdFuzzer::new(QueueScheduler::new(), feedback, objective);
        let carry = Carry {
            inputs: vec![BytesInput::new(vec![1]), BytesInput::new(vec![2])],
            history: vec![0, 3, 0, 7],
        };
        take_in(&mut fuzzer, &mut state, &carry).expect("the carry is taken in");
        let metadata = state
            .named_metadata::<MapFeedbackMetadata<u8>>("edges")
            .expect("the feedback's history");
        assert_eq!(metadata.history_map, [0, 3, 0, 7]);
        assert_eq!(metadata.num_covered_map_indexes, 2);
        assert_eq!(state.corpus().count(), 2);
    }

    /// Runs of the peer's file this core has by name, and of the one it does not.
    static HELD: AtomicU64 = AtomicU64::new(0);
    static FRESH: AtomicU64 = AtomicU64::new(0);
    const HELD_MARK: &[u8] = b"a peer's copy of an entry this core already holds: 4f1d9c2b7a";
    const FRESH_MARK: &[u8] = b"an entry that only the peer has found so far: 8e03b6d5c1f2";

    fn counts_marks(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        let bytes = input.peek_bytes(input.len()).unwrap_or_default();
        if bytes == HELD_MARK {
            HELD.fetch_add(1, Relaxed);
        }
        if bytes == FRESH_MARK {
            FRESH.fetch_add(1, Relaxed);
        }
        Ok(())
    }

    #[test]
    fn a_peers_entry_this_core_has_is_not_run_again() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let (own, peer) = (out.path().join("a/corpus"), out.path().join("peer"));
        std::fs::create_dir_all(&own).expect("own");
        std::fs::create_dir_all(&peer).expect("peer");
        std::fs::write(own.join("shared"), b"own").expect("own entry");
        std::fs::write(peer.join("shared"), HELD_MARK).expect("held");
        std::fs::write(peer.join("new"), FRESH_MARK).expect("fresh");
        let mut options = Options::new(
            counts_marks,
            Duration::from_millis(500),
            out.path().join("a"),
        );
        options.seed = Some(4);
        options.prune = false;
        options.sync = vec![peer];
        fuzz(&options).expect("the loop runs");
        assert!(FRESH.load(Relaxed) > 0, "the peer's own entry is taken in");
        assert_eq!(HELD.load(Relaxed), 0);
    }

    /// Whether the slow target has been through already.
    static SLOWED: AtomicBool = AtomicBool::new(false);

    /// How long [`slow_once`] sleeps: past the CPU limit on the wall clock, the run a loaded
    /// runner gives linear work (#3796), and within the wall clock's limit.
    const SLOW_ONCE: Duration = Duration::from_millis(2500);

    /// Takes [`SLOW_ONCE`] for its first input, asleep: no CPU time, so neither of the
    /// monitor's limits is passed, and longer than LibAFL's timer would be were the backstop
    /// the CPU limit or less.
    fn slow_once(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        if !SLOWED.swap(true, Relaxed) {
            std::thread::sleep(SLOW_ONCE);
        }
        Ok(())
    }

    #[test]
    fn a_run_that_waits_past_its_cpu_limit_is_no_timeout_and_the_backstop_lets_it_end() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let mut options = Options::new(slow_once, Duration::from_secs(30), out.path().join("a"));
        options.seed = Some(5);
        guard::install(guard::Config {
            target: options.name.clone(),
            sink: guard::Sink::Beside(options.out.join("crashes")),
            rss_limit_mb: options.rss_limit_mb,
            timeout: EXEC_TIMEOUT,
        })
        .expect("the monitor starts");
        assert!(
            EXEC_TIMEOUT < SLOW_ONCE && SLOW_ONCE < guard::wall_limit(EXEC_TIMEOUT),
            "past the CPU limit on the wall clock, within the wall clock's"
        );
        let began = Instant::now();
        let pieces = chunks(&regions(), options.chunk);
        let plan = Plan {
            observed: &pieces,
            until: Some(began + Duration::from_secs(30)),
            hard: began + options.duration,
            max_execs: Some(1),
            with_seeds: false,
            before: 0,
            began,
            fuzz_before: (0, Duration::ZERO),
            carry: None,
        };
        SLOWED.store(false, Relaxed);
        let done = round(&options, &plan).expect("the round runs");
        assert!(SLOWED.load(Relaxed), "the slow input ran");
        assert!(
            done.report.executions >= 1,
            "it ran to its end: {:?}",
            done.report
        );
        assert_eq!(
            std::fs::read_dir(options.out.join("crashes")).map_or(0, |dir| dir.flatten().count()),
            0,
            "a run under the limit saves no timeout"
        );
    }

    /// Counter 0 always; counter 200, a piece no seed touches, for an input that starts with 7.
    /// An input takes 1 ms of the test clock.
    fn late(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        MOVED_MS.fetch_add(1, Relaxed);
        STAND_IN[0].fetch_add(1, Relaxed);
        if input.peek_bytes(1).is_some_and(|first| first == [7]) {
            STAND_IN[200].fetch_add(1, Relaxed);
        }
        Ok(())
    }

    /// #3059: a pruned round observes only the pieces the corpus touched, so an input that
    /// reached a counter outside them showed no new edge and was lost: `magic` was solved or not
    /// by where the linker put its branch. Such an input is kept, and the next scan observes
    /// its piece.
    ///
    /// The run's 3 s are the test clock's, which are 3000 inputs: on the wall clock, a runner
    /// whose disk held one write for 3 s left the loop no time at all (#4347).
    #[test]
    fn an_input_that_reaches_a_pruned_piece_is_kept_and_its_piece_observed() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let seeds = out.path().join("seeds");
        std::fs::create_dir_all(&seeds).expect("a seeds folder");
        std::fs::write(seeds.join("zeros"), [0, 0, 0]).expect("a seed");
        MOVED_MS.store(0, Relaxed);
        let mut options = Options::new(late, Duration::from_secs(3), out.path().join("run"));
        options.clock = test_now;
        options.seed = Some(4);
        options.chunk = 16;
        options.seeds = vec![seeds];
        let report = fuzz(&options).expect("the loop runs");
        assert_eq!(
            report.observed, 32,
            "the piece of counter 200 joined that of counter 0: {report:?}"
        );
        assert!(report.end_edges >= 2, "{report:?}");
    }

    /// Takes 100 ms for an input, as `kql` does under instrumentation.
    fn slow(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        std::thread::sleep(Duration::from_millis(100));
        Ok(())
    }

    /// Milliseconds the test clock has been moved since [`test_now`]'s first reading.
    static MOVED_MS: AtomicU64 = AtomicU64::new(0);

    /// A clock that moves only when [`late`] or [`slow_on_the_test_clock`] runs: the same every run, on
    /// whatever load the runner is under.
    fn test_now() -> Instant {
        static BASE: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
        *BASE.get_or_init(Instant::now) + Duration::from_millis(MOVED_MS.load(Relaxed))
    }

    /// [`slow`] on the test clock: it moves the clock 100 ms and does not wait.
    fn slow_on_the_test_clock(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        MOVED_MS.fetch_add(100, Relaxed);
        Ok(())
    }

    /// The loop's deadline is its own bookkeeping, measured on `Options::clock`: the test
    /// moves that clock and never waits, so how fast the runner is changes nothing (#3735).
    #[test]
    fn a_slow_target_and_a_corpus_that_cannot_load_in_time_still_end_the_loop_on_time() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        MOVED_MS.store(0, Relaxed);
        let out = tempfile::tempdir().expect("a temporary directory");
        // 100 seeds at 100 ms: the load alone takes 10 s, twice the budget (#2965).
        let seeds = out.path().join("seeds");
        std::fs::create_dir_all(&seeds).expect("a seeds folder");
        for number in 0..100u8 {
            std::fs::write(seeds.join(format!("seed{number}")), [number, 1, 2]).expect("a seed");
        }
        let run_out = out.path().join("run");
        let mut options = Options::new(
            slow_on_the_test_clock,
            Duration::from_secs(5),
            run_out.clone(),
        );
        options.seed = Some(5);
        options.seeds = vec![seeds];
        options.clock = test_now;
        let report = fuzz(&options).expect("the loop runs");
        // Inputs run while the clock reads before the 5 s deadline: the first 50 seeds, at
        // 0 ms to 4,900 ms. The other 50 are let go by, and the clock stops at the deadline.
        assert_eq!(MOVED_MS.load(Relaxed), 5_000, "{report:?}");
        assert_eq!(report.elapsed, Duration::from_secs(5), "{report:?}");
        // The figures are the target's runs only, not the inputs let go by after the deadline.
        assert_eq!(report.executions, 50, "{report:?}");
        assert_eq!(report.loop_executions, 0, "{report:?}");
        let stats = read_stats(&run_out).expect("stats.json was written");
        assert_eq!(stats.executions, report.executions);
        assert_eq!(stats.elapsed_ms, 5_000, "{stats:?}");
    }

    #[test]
    fn inputs_let_go_by_after_the_deadline_are_not_fuzz_executions() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        // No seeds: eight random inputs start the corpus (0.8 s). Then each corpus entry goes
        // through stages that run up to a hundred and more inputs, so the 2-second deadline
        // falls inside a stage, whose rest the harness lets go by.
        let mut options = Options::new(slow, Duration::from_secs(2), out.path().join("run"));
        options.seed = Some(9);
        let report = fuzz(&options).expect("the loop runs");
        let stats = read_stats(&out.path().join("run")).expect("stats.json was written");
        // At 100 ms an input, 2 s hold at most 20 runs (and a couple in flight at the edge):
        // every input let go by would add to these if it were counted.
        assert!(report.executions <= 22, "{report:?}");
        assert!(report.loop_executions <= 14, "{report:?}");
        assert_eq!(stats.executions, report.executions, "{stats:?}");
        assert_eq!(stats.fuzz_executions, report.loop_executions, "{stats:?}");
        assert!(stats.fuzz_executions <= stats.executions, "{stats:?}");
    }

    #[test]
    fn a_killed_process_s_unfinished_writes_are_removed_and_real_files_kept() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        for name in [
            "stats.partial",
            ".abc.partial",
            ".x.tmp",
            "stats.json",
            "entry",
        ] {
            std::fs::write(dir.path().join(name), "x").expect("a file");
        }
        remove_unfinished_writes(dir.path());
        let mut left: Vec<_> = std::fs::read_dir(dir.path())
            .expect("the folder")
            .flatten()
            .map(|entry| entry.file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(left, ["entry", "stats.json"]);
    }

    #[test]
    fn only_a_missing_file_is_a_vanished_one() {
        let missing = std::io::Error::from(std::io::ErrorKind::NotFound);
        assert!(is_vanished_file(&libafl::Error::os_error(missing, "read")));
        let denied = std::io::Error::from(std::io::ErrorKind::PermissionDenied);
        assert!(!is_vanished_file(&libafl::Error::os_error(denied, "read")));
        assert!(!is_vanished_file(&libafl::Error::unknown("x")));
    }

    /// Bumps the stand-in counter as often as the first byte says: a different hit-count
    /// bucket is new coverage to `MaxMapFeedback`.
    fn bump(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        let times: u8 = input.arbitrary()?;
        for _ in 0..times % 16 {
            STAND_IN[0].fetch_add(1, Relaxed);
        }
        Ok(())
    }

    /// Runs of the target by `counts_runs`.
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    /// Counts its runs; each input first byte has a counter of its own.
    fn counts_runs(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        RUNS.fetch_add(1, Relaxed);
        let first: u8 = input.arbitrary().unwrap_or(0);
        STAND_IN[usize::from(first)].fetch_add(1, Relaxed);
        Ok(())
    }

    #[test]
    fn a_pruned_run_runs_each_corpus_entry_once_at_startup() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let seeds = out.path().join("seeds");
        std::fs::create_dir_all(&seeds).expect("a seeds folder");
        for number in 0..12u8 {
            std::fs::write(seeds.join(format!("seed{number}")), [number, 7, 7]).expect("a seed");
        }
        let mut options = Options::new(counts_runs, Duration::from_secs(5), out.path().join("a"));
        options.seed = Some(11);
        options.seeds = vec![seeds];
        options.chunk = 16;
        guard::install(guard::Config {
            target: options.name.clone(),
            sink: guard::Sink::Beside(options.out.join("crashes")),
            rss_limit_mb: options.rss_limit_mb,
            timeout: EXEC_TIMEOUT,
        })
        .expect("the monitor starts");
        let began = Instant::now();
        let pieces = chunks(&regions(), options.chunk);
        let plan = |observed, until, carry, with_seeds| Plan {
            observed,
            until,
            hard: began + options.duration,
            max_execs: Some(0),
            with_seeds,
            before: 0,
            began,
            fuzz_before: (0, Duration::ZERO),
            carry,
        };
        RUNS.store(0, Relaxed);
        let scan = round(&options, &plan(&pieces, None, None, true)).expect("the scan runs");
        assert_eq!(RUNS.load(Relaxed), 12, "the scan runs each seed once");
        assert_eq!(
            scan.report.end_edges, 12,
            "each seed's first byte has a counter of its own: {:?}",
            scan.report
        );
        let keep = if scan.touched.is_empty() {
            pieces.clone()
        } else {
            scan.touched
        };
        let carry = Carry {
            history: project(&scan.loaded.history, &pieces, &keep),
            inputs: scan.loaded.inputs,
        };
        let fuzzing = plan(&keep, Some(began), Some(carry), false);
        let done = round(&options, &fuzzing).expect("the round runs");
        assert_eq!(RUNS.load(Relaxed), 12, "the round loads nothing again");
        assert_eq!(done.report.corpus, 12, "{:?}", done.report);
        assert_eq!(done.report.executions, 0, "{:?}", done.report);
        assert_eq!(done.report.start_edges, scan.report.end_edges);
        // The scan saved each entry; taking them in again writes no second file.
        let files = |hidden: bool| {
            std::fs::read_dir(options.out.join("corpus"))
                .expect("the corpus folder")
                .flatten()
                .filter(|entry| entry.file_name().to_string_lossy().starts_with('.') == hidden)
                .count()
        };
        assert_eq!(files(false), 12, "one file for each entry, none twice");
        assert_eq!(files(true), 12, "one lock file for each entry");
    }

    #[test]
    fn the_loop_runs_for_its_time_on_the_stand_in_map_and_learns() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let options = Options {
            seed: Some(7),
            ..Options::new(bump, Duration::from_secs(1), out.path().to_path_buf())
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

    #[test]
    fn a_vanished_file_is_gone_by_only_while_syncing_and_not_fifty_times_running() {
        let gone = || libafl::Error::os_error(std::io::ErrorKind::NotFound.into(), "read");
        assert_eq!(tolerate(&gone(), true, 0), Some(1));
        assert_eq!(tolerate(&gone(), true, 7), Some(8));
        assert_eq!(tolerate(&gone(), true, 49), Some(50));
        assert_eq!(
            tolerate(&gone(), true, 50),
            None,
            "the fiftieth in a row ends it"
        );
        assert_eq!(tolerate(&gone(), true, 51), None);
        assert_eq!(
            tolerate(&gone(), false, 0),
            None,
            "a core that syncs from none"
        );
        let denied = libafl::Error::os_error(std::io::ErrorKind::PermissionDenied.into(), "read");
        assert_eq!(tolerate(&denied, true, 0), None);
        assert_eq!(tolerate(&libafl::Error::unknown("x"), true, 0), None);
    }

    #[test]
    fn a_run_starts_from_its_corpus_folder_when_it_holds_entries_and_from_the_seeds_otherwise() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let seed = dir.path().join("seed");
        std::fs::write(&seed, "s").expect("a seed");
        let missing = dir.path().join("missing-seed");
        let mut options = Options::new(bump, Duration::from_secs(1), dir.path().join("out"));
        options.seeds = vec![seed.clone(), missing];
        let own = options.out.join("corpus");
        // No folder: the seeds that exist.
        assert_eq!(initial_inputs(&options, false), std::slice::from_ref(&seed));
        assert_eq!(initial_inputs(&options, true), std::slice::from_ref(&seed));
        // Only a hidden file (LibAFL's lock): not an entry.
        std::fs::create_dir_all(&own).expect("the corpus");
        std::fs::write(own.join(".lock"), "x").expect("a hidden file");
        assert_eq!(initial_inputs(&options, false), std::slice::from_ref(&seed));
        // An entry: the folder, and the seeds only when they are asked for.
        std::fs::write(own.join("entry"), "x").expect("an entry");
        assert_eq!(initial_inputs(&options, false), std::slice::from_ref(&own));
        assert_eq!(initial_inputs(&options, true), [own, seed]);
    }

    #[test]
    fn a_round_with_no_inputs_left_to_run_runs_none() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let seeds = out.path().join("seeds");
        std::fs::create_dir_all(&seeds).expect("a seeds folder");
        std::fs::write(seeds.join("a"), [1, 2, 3]).expect("a seed");
        let mut options = Options::new(counts_runs, Duration::from_secs(30), out.path().join("a"));
        options.seed = Some(3);
        options.seeds = vec![seeds];
        guard::install(guard::Config {
            target: options.name.clone(),
            sink: guard::Sink::Beside(options.out.join("crashes")),
            rss_limit_mb: options.rss_limit_mb,
            timeout: EXEC_TIMEOUT,
        })
        .expect("the monitor starts");
        let began = Instant::now();
        let pieces = chunks(&regions(), options.chunk);
        let plan = |until, max_execs, carry, with_seeds| Plan {
            observed: &pieces,
            until,
            hard: began + options.duration,
            max_execs,
            with_seeds,
            before: 0,
            began,
            fuzz_before: (0, Duration::ZERO),
            carry,
        };
        let scan = round(&options, &plan(None, Some(0), None, true)).expect("the scan runs");
        let carry = Carry {
            history: scan.loaded.history,
            inputs: scan.loaded.inputs,
        };
        // Nothing was run by the load, and none may run: `0 < 0` is false.
        let later = Some(began + Duration::from_secs(30));
        RUNS.store(0, Relaxed);
        let done = round(&options, &plan(later, Some(0), Some(carry), false)).expect("the round");
        assert_eq!(done.report.loop_executions, 0, "{:?}", done.report);
        assert_eq!(RUNS.load(Relaxed), 0);
    }

    static SAW_TOKEN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

    /// Notes an input that holds the dictionary's token.
    fn looks_for_the_token(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        let bytes = input.peek_bytes(input.len()).unwrap_or_default();
        if bytes.windows(9).any(|window| window == b"TOKEN-XYZ") {
            SAW_TOKEN.store(true, Relaxed);
        }
        Ok(())
    }

    #[test]
    fn the_dictionary_is_put_into_inputs_and_an_empty_one_is_not_added() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let mut options = Options::new(
            looks_for_the_token,
            Duration::from_secs(4),
            out.path().to_path_buf(),
        );
        options.seed = Some(21);
        options.tokens = vec![b"TOKEN-XYZ".to_vec()];
        SAW_TOKEN.store(false, Relaxed);
        fuzz(&options).expect("the loop runs");
        assert!(
            SAW_TOKEN.load(Relaxed),
            "a token was never put into an input"
        );
    }

    #[test]
    fn a_rate_is_the_inputs_over_the_seconds() {
        let report = |executions, elapsed| Report {
            instrumented: 0,
            executions,
            corpus: 0,
            start_edges: 0,
            end_edges: 0,
            elapsed,
            loop_executions: 0,
            loop_elapsed: Duration::ZERO,
            observed: 0,
        };
        assert!((report(500, Duration::from_secs(10)).per_second() - 50.0).abs() < 1e-9);
        assert!((report(3, Duration::from_millis(500)).per_second() - 6.0).abs() < 1e-9);
        assert!(
            report(5, Duration::ZERO).per_second() > 1e9,
            "no time at all is not a rate of one"
        );
    }

    #[test]
    fn the_maps_are_the_regions_the_hooks_hold() {
        let held = regions();
        let maps = maps();
        assert!(!maps.is_empty());
        assert_eq!(maps.len(), held.len());
        for (map, &(start, length)) in maps.iter().zip(&held) {
            assert_eq!(map.len(), length);
            assert_eq!(map.as_ptr() as usize, start);
        }
    }

    #[test]
    fn the_stats_are_written_first_and_then_every_quarter_second() {
        assert!(stats_due(None));
        assert!(!stats_due(Some(Duration::ZERO)));
        assert!(!stats_due(Some(
            STATS_EVERY
                .checked_sub(Duration::from_millis(1))
                .expect("a quarter second is more than a millisecond")
        )));
        assert!(stats_due(Some(STATS_EVERY)));
        assert!(stats_due(Some(STATS_EVERY + Duration::from_millis(1))));
    }

    #[test]
    fn a_run_syncs_only_when_it_has_peers() {
        let mut options = Options::new(bump, Duration::from_secs(1), PathBuf::from("o"));
        assert!(!is_syncing(&options));
        options.sync = vec![PathBuf::from("peer")];
        assert!(is_syncing(&options));
    }

    #[test]
    fn a_history_is_cut_to_the_pieces_kept_where_each_lies() {
        let history: Vec<u8> = (0..12).collect();
        let pieces = [(0, 4), (4, 4), (8, 4)];
        assert_eq!(project(&history, &pieces, &pieces), history);
        assert_eq!(
            project(&history, &pieces, &[(4, 4), (8, 4)]),
            [4, 5, 6, 7, 8, 9, 10, 11]
        );
        assert_eq!(project(&history, &pieces, &[(8, 4)]), [8, 9, 10, 11]);
        assert_eq!(
            project(&history, &pieces, &[(0, 4), (8, 4)]),
            [0, 1, 2, 3, 8, 9, 10, 11]
        );
        assert!(project(&history, &pieces, &[]).is_empty());
        // A history shorter than the pieces is cut where it ends.
        assert_eq!(project(&history[..6], &pieces, &[(4, 4)]), [4, 5]);
    }

    #[test]
    fn the_fuzzing_figures_leave_out_what_loading_the_corpus_ran() {
        let _one = ONE_LOOP_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let out = tempfile::tempdir().expect("a temporary directory");
        let seeds = out.path().join("seeds");
        std::fs::create_dir_all(&seeds).expect("a seeds folder");
        for number in 0..12u8 {
            std::fs::write(seeds.join(format!("seed{number}")), [number, 7, 7]).expect("a seed");
        }
        let mut options = Options::new(counts_runs, Duration::from_secs(5), out.path().join("a"));
        options.seed = Some(13);
        options.seeds = vec![seeds];
        guard::install(guard::Config {
            target: options.name.clone(),
            sink: guard::Sink::Beside(options.out.join("crashes")),
            rss_limit_mb: options.rss_limit_mb,
            timeout: EXEC_TIMEOUT,
        })
        .expect("the monitor starts");
        let began = Instant::now();
        let pieces = chunks(&regions(), options.chunk);
        let plan = Plan {
            observed: &pieces,
            until: Some(began + Duration::from_secs(5)),
            hard: began + options.duration,
            max_execs: Some(400),
            with_seeds: true,
            before: 0,
            began,
            fuzz_before: (0, Duration::ZERO),
            carry: None,
        };
        let done = round(&options, &plan).expect("the round runs");
        let report = &done.report;
        assert!(report.executions >= 400, "{report:?}");
        assert_eq!(report.loop_executions + 12, report.executions, "{report:?}");
        let stats = read_stats(&options.out).expect("stats.json was written");
        assert_eq!(stats.executions, report.executions, "{stats:?}");
        assert_eq!(stats.fuzz_executions, report.loop_executions, "{stats:?}");
    }
}
