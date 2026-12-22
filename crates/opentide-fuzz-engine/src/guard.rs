//! What stands between a failing target and the loop (#2762): the signature of each
//! failure, the time limit and the memory cap.
//!
//! LibAFL's in-process handler saves the input that was running and ends the process
//! (status 55), whatever failed. This module adds what it does not say:
//!
//! - a **panic hook** that saves the input and writes the panic's message and location to
//!   `<sha>.json` beside it (the name LibAFL gives the input, so the two sit side by
//!   side), as a [`Failure`];
//! - a **monitor thread** that polls every 25 ms for a run past its time (see below) and
//!   for a resident set over the cap (4 GB, read from `/proc/self/status` as libFuzzer's
//!   `-rss_limit_mb` does; not `RLIMIT_AS`, which counts the address space that thread stacks
//!   reserve), saves the input itself, writes the signature `timeout` or `out-of-memory` and
//!   ends the process with LibAFL's status (55). It cannot hand that to LibAFL's handler: the
//!   handler expects to run on the thread that runs the target, and run from this one it dies
//!   with a double crash and saves nothing.
//!
//! A run's time is the **CPU time** the process used since the run began
//! (`CLOCK_PROCESS_CPUTIME_ID`), not the wall clock (#3796): a runner that is loaded, or a
//! process the scheduler leaves waiting, stops that clock, so linear work that took 2 s of a
//! stalled runner's wall clock is no timeout, and a run that loops still burns CPU and is one.
//! The process's clock, not the run thread's: a target may run its work on threads of its own
//! (#2838, `plant-thread-spin`), and the process's other threads (this monitor, idle runtimes)
//! use next to none. A run blocked without using CPU (a deadlock, a wait that never ends) is
//! caught by the wall clock at [`WALL_FACTOR`] times the limit ([`wall_limit`]).
//!
//! Inputs with one signature are one crash: [`Failure::signature`] is the grouping key,
//! built to be the same for the same bug on different inputs (see [`normalise`]).

use libafl::inputs::{BytesInput, Input};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard, OnceLock};
use std::time::{Duration, Instant};

/// The CPU time of a run, in milliseconds, past which it is a timeout: [`EXEC_TIMEOUT`].
pub const EXEC_TIMEOUT_MS: u64 = 2000;

/// A run that uses more CPU time than this is a timeout, and an objective like a crash.
pub const EXEC_TIMEOUT: Duration = Duration::from_millis(EXEC_TIMEOUT_MS);

/// How many times its CPU limit a run may take on the wall clock: past that, a run that has
/// not used its CPU time is blocked, and a timeout too. Ten: #3796's stall was four times a
/// run's usual time on a loaded runner, and a deadlock is still caught in 20 s.
pub const WALL_FACTOR: u32 = 10;

/// The wall-clock time a run with a CPU limit of `limit` may take.
#[must_use]
pub fn wall_limit(limit: Duration) -> Duration {
    limit.saturating_mul(WALL_FACTOR)
}

/// The resident-set cap, in megabytes, unless `--rss-limit-mb` says otherwise.
pub const DEFAULT_RSS_LIMIT_MB: u64 = 4096;

/// How often the monitor looks.
const POLL: Duration = Duration::from_millis(25);

/// The longest the message part of a signature is.
const SIGNATURE_MESSAGE: usize = 160;

/// What kind of failure a signature is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    /// A panic: the message and the location.
    Panic,
    /// A run past its CPU time ([`EXEC_TIMEOUT`]), or blocked past the wall clock's
    /// ([`wall_limit`]).
    Timeout,
    /// A resident set past the cap.
    OutOfMemory,
    /// The process died with no panic and no limit hit: a stack overflow, or a signal.
    Crash,
}

/// What the sidecar `<sha>.json` of a saved input holds.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Failure {
    /// The failure's kind.
    pub kind: Kind,
    /// The grouping key: two inputs with the same one are the same crash.
    pub signature: String,
    /// The panic's message as it was, or what the limit saw.
    pub message: String,
    /// Where the panic was (`file:line:col`), when it was.
    pub location: Option<String>,
    /// The target that failed.
    pub target: String,
    /// The input's name (LibAFL's, a hash of its bytes).
    pub input: String,
    /// The input's size in bytes.
    pub size: usize,
}

impl Failure {
    /// A signature of `kind` for an input of `bytes`, to be written beside it.
    #[must_use]
    pub fn new(
        kind: Kind,
        message: &str,
        location: Option<&str>,
        origin: Option<&str>,
        target: &str,
        bytes: &[u8],
    ) -> Self {
        let signature = match kind {
            Kind::Panic => panic_signature(message, location, origin),
            Kind::Timeout => "timeout".to_string(),
            Kind::OutOfMemory => "out-of-memory".to_string(),
            Kind::Crash => format!("crash: {}", normalise(message)),
        };
        Self {
            kind,
            signature,
            message: message.to_string(),
            location: location.map(str::to_string),
            target: target.to_string(),
            input: name_of(bytes),
            size: bytes.len(),
        }
    }
}

/// The name LibAFL gives an input of `bytes` when it saves it.
#[must_use]
pub fn name_of(bytes: &[u8]) -> String {
    BytesInput::new(bytes.to_vec()).generate_name(None)
}

/// A message with what varies from one input to the next taken out, so that one bug is
/// one signature: the first line only, string literals as `"_"` (an assertion prints the
/// whole input), digit runs and `0x` numbers as `#`, at most [`SIGNATURE_MESSAGE`] characters.
#[must_use]
pub fn normalise(message: &str) -> String {
    let first = message.lines().next().unwrap_or_default();
    let mut out = String::new();
    let mut chars = first.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => {
                // A string literal: up to the next unescaped quote.
                while let Some(d) = chars.next() {
                    if d == '\\' {
                        chars.next();
                    } else if d == '"' {
                        break;
                    }
                }
                out.push_str("\"_\"");
            }
            '0' if chars.peek() == Some(&'x') => {
                chars.next();
                while chars.peek().is_some_and(char::is_ascii_hexdigit) {
                    chars.next();
                }
                out.push_str("0x#");
            }
            d if d.is_ascii_digit() => {
                while chars.peek().is_some_and(char::is_ascii_digit) {
                    chars.next();
                }
                out.push('#');
            }
            other => out.push(other),
        }
    }
    out.chars().take(SIGNATURE_MESSAGE).collect()
}

/// Whether `location` is in the standard library or a dependency, where a panic says nothing
/// about which of our callers broke the rule.
fn is_foreign(location: &str) -> bool {
    location.starts_with("/rustc/")
        || location.contains("/library/")
        || location.contains("/.cargo/registry/")
        || location.contains("/.cargo/git/")
}

/// The signature of a panic: its location (and, when that is foreign code, the first frame of
/// ours `origin` gives) and its normalised message.
fn panic_signature(message: &str, location: Option<&str>, origin: Option<&str>) -> String {
    let place = match (location, origin) {
        (Some(place), Some(origin)) if is_foreign(place) => format!("{origin} (in {place})"),
        (Some(place), _) => place.to_string(),
        (None, Some(origin)) => origin.to_string(),
        (None, None) => "unknown location".to_string(),
    };
    format!("{place}: {}", normalise(message))
}

/// The first workspace frame (`file:line:col` under `crates/`) of a printed backtrace.
#[must_use]
pub fn first_own_frame(backtrace: &str) -> Option<String> {
    backtrace
        .lines()
        .filter_map(|line| line.trim().strip_prefix("at "))
        .find(|place| {
            !is_foreign(place)
                && place.contains("/crates/")
                && !place.contains("opentide-fuzz-engine")
        })
        .map(|place| {
            // Without the checkout's directory, so that two checkouts group together.
            place
                .split_once("crates/")
                .map_or_else(|| place.to_string(), |(_, rest)| format!("crates/{rest}"))
        })
}

/// The path a panic's `file:line:col` has, from the hook's location.
fn location_of(info: &std::panic::PanicHookInfo<'_>) -> Option<String> {
    info.location()
        .map(|place| format!("{}:{}:{}", place.file(), place.line(), place.column()))
}

/// The panic's message.
fn message_of(info: &std::panic::PanicHookInfo<'_>) -> String {
    let payload = info.payload();
    payload
        .downcast_ref::<&str>()
        .map(|text| (*text).to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "Box<dyn Any>".to_string())
}

/// Where a failure's signature goes.
#[derive(Clone, Debug)]
pub enum Sink {
    /// `<dir>/<sha>.json`, beside the input LibAFL saves to the same directory.
    Beside(PathBuf),
    /// One file, for a probe (`triage`, `cmin`) that reads it back.
    File(PathBuf),
}

/// What [`install`] is given.
#[derive(Clone, Debug)]
pub struct Config {
    /// The target's name, for the signature.
    pub target: String,
    /// Where signatures go.
    pub sink: Sink,
    /// The resident-set cap, in megabytes; 0 is none.
    pub rss_limit_mb: u64,
    /// The CPU time one run may use (and ten times it on the wall clock, [`wall_limit`]).
    pub timeout: Duration,
}

static CONFIG: OnceLock<Config> = OnceLock::new();

/// The bytes the target is running on, for the signature of what it does to them.
static CURRENT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// When the run began, in nanoseconds past [`epoch`] plus one; 0 while no run is going.
static STARTED: AtomicU64 = AtomicU64::new(0);

/// The process's CPU time when the run began, in nanoseconds ([`cpu_nanos`]). Stored before
/// [`STARTED`], so that a monitor that sees a run's mark sees its CPU time or a later one's,
/// never an earlier one: a mismatch can only make a run look shorter.
static CPU_AT_START: AtomicU64 = AtomicU64::new(0);

fn epoch() -> Instant {
    static EPOCH: OnceLock<Instant> = OnceLock::new();
    *EPOCH.get_or_init(Instant::now)
}

/// Nanoseconds past [`epoch`] on the wall clock (monotonic).
fn wall_nanos() -> u64 {
    u64::try_from(epoch().elapsed().as_nanos()).unwrap_or(u64::MAX)
}

/// The CPU time this process has used, every thread's, in nanoseconds.
fn cpu_nanos() -> u64 {
    let now = rustix::time::clock_gettime(rustix::time::ClockId::ProcessCPUTime);
    let seconds = u64::try_from(now.tv_sec).unwrap_or(0);
    let nanos = u64::try_from(now.tv_nsec).unwrap_or(0);
    seconds.saturating_mul(1_000_000_000).saturating_add(nanos)
}

fn lock() -> MutexGuard<'static, Vec<u8>> {
    CURRENT
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Marks the start of a run of the target on `bytes`.
pub fn enter(bytes: &[u8]) {
    {
        let mut current = lock();
        current.clear();
        current.extend_from_slice(bytes);
    }
    CPU_AT_START.store(cpu_nanos(), Ordering::Relaxed);
    STARTED.store(wall_nanos().saturating_add(1), Ordering::Release);
}

/// Marks the end of a run.
pub fn leave() {
    STARTED.store(0, Ordering::Release);
}

/// Writes `signature` where the configuration says, atomically.
fn write(config: &Config, signature: &Failure) {
    let path = match &config.sink {
        Sink::Beside(dir) => dir.join(format!("{}.json", signature.input)),
        Sink::File(path) => path.clone(),
    };
    let Ok(text) = serde_json::to_string(signature) else {
        return;
    };
    replace(&path, text.as_bytes());
}

/// The hidden file `path` is written under until it is whole. Hidden, because a process killed
/// between making it and writing it leaves it behind, and what lists a crashes folder skips
/// hidden files: a name in plain sight was collected as a crash of its own (#4347).
pub(crate) fn partial_of(path: &Path) -> PathBuf {
    let name = path
        .file_name()
        .map(|name| name.to_string_lossy())
        .unwrap_or_default();
    path.with_file_name(format!(".{name}.partial"))
}

/// Puts `bytes` at `path` whole or not at all.
fn replace(path: &Path, bytes: &[u8]) {
    let partial = partial_of(path);
    if std::fs::write(&partial, bytes).is_ok() {
        let _ = std::fs::rename(&partial, path);
    }
}

/// Records a failure of a run on `bytes`: the input, when it goes beside its signature, and then
/// the signature.
///
/// The input comes first. The process may be killed before the second (a run past its memory cap
/// goes on while the disk takes the two files): an input with no signature is probed for one, a
/// signature with no input is a crash lost (#4347). LibAFL saves a panic's input again, under a
/// second name; `collect` keeps one.
fn record(
    config: &Config,
    bytes: &[u8],
    kind: Kind,
    message: &str,
    location: Option<&str>,
    origin: Option<&str>,
) {
    if let Sink::Beside(dir) = &config.sink {
        replace(&dir.join(name_of(bytes)), bytes);
    }
    let signature = Failure::new(kind, message, location, origin, &config.target, bytes);
    write(config, &signature);
}

/// Ends the process after a limit was hit, the way the in-process handler would: the input is
/// saved beside its signature and the status is 55. A probe has no folder to save to, and aborts.
fn finish(config: &Config, kind: Kind, message: &str) -> ! {
    let bytes = lock().clone();
    record(config, &bytes, kind, message, None, None);
    if matches!(config.sink, Sink::Beside(_)) {
        std::process::exit(55);
    }
    std::process::abort();
}

/// The resident set of this process, in kilobytes, from `/proc/self/status`.
#[must_use]
pub fn resident_kb() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    status
        .lines()
        .find_map(|line| line.strip_prefix("VmRSS:"))
        .and_then(|rest| rest.split_whitespace().next())
        .and_then(|number| number.parse().ok())
}

/// Installs the panic hook and starts the monitor. Once per process.
///
/// # Errors
/// When the sink's directory cannot be made.
pub fn install(config: Config) -> std::io::Result<()> {
    if let Sink::Beside(dir) = &config.sink {
        std::fs::create_dir_all(dir)?;
    }
    if CONFIG.set(config).is_err() {
        return Ok(());
    }
    let _ = epoch();
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if let Some(config) = CONFIG.get()
            && STARTED.load(Ordering::Acquire) != 0
        {
            let backtrace = std::backtrace::Backtrace::force_capture().to_string();
            let origin = first_own_frame(&backtrace);
            let bytes = lock().clone();
            record(
                config,
                &bytes,
                Kind::Panic,
                &message_of(info),
                location_of(info).as_deref(),
                origin.as_deref(),
            );
        }
        previous(info);
    }));
    let spawned = std::thread::Builder::new()
        .name("fuzz-monitor".into())
        .spawn(monitor);
    spawned.map(|_| ())
}

/// What a run under way has spent so far.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Spent {
    /// The process's CPU time since the run began.
    cpu: Duration,
    /// The wall-clock time since it began.
    wall: Duration,
}

/// What a run marked at `started` (see [`STARTED`]: its start in nanoseconds past [`epoch`],
/// plus one), when the process had used `cpu_at_start`, has spent by `wall_now` and `cpu_now`
/// (in nanoseconds, as the marks are); `None` when no run is marked. A clock behind its mark has
/// spent nothing.
fn spent(started: u64, cpu_at_start: u64, wall_now: u64, cpu_now: u64) -> Option<Spent> {
    (started != 0).then(|| Spent {
        cpu: Duration::from_nanos(cpu_now.saturating_sub(cpu_at_start)),
        wall: Duration::from_nanos(wall_now.saturating_sub(started - 1)),
    })
}

/// What the run under way has spent, by the clocks now.
fn spent_now() -> Option<Spent> {
    let started = STARTED.load(Ordering::Acquire);
    let cpu_at_start = CPU_AT_START.load(Ordering::Relaxed);
    // The clocks are read after the marks, so that neither reading is older than its mark.
    spent(started, cpu_at_start, wall_nanos(), cpu_nanos())
}

/// Which of its limits a run is past.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Overrun {
    /// More CPU time than the limit.
    Cpu,
    /// Not that, but more wall-clock time than [`wall_limit`]: the run is blocked.
    Wall,
}

/// Which limit a run that has spent `spent` is past, with a CPU limit of `limit` (exactly a
/// limit is not past it). CPU time first: a run past both used its CPU.
fn overrun(spent: Spent, limit: Duration) -> Option<Overrun> {
    if spent.cpu > limit {
        Some(Overrun::Cpu)
    } else if spent.wall > wall_limit(limit) {
        Some(Overrun::Wall)
    } else {
        None
    }
}

/// What a timeout's signature file says of it.
fn timeout_message(overrun: Overrun, spent: Spent, limit: Duration) -> String {
    match overrun {
        Overrun::Cpu => format!("a run used more than {} ms of CPU time", limit.as_millis()),
        Overrun::Wall => format!(
            "a run was blocked: more than {} ms on the wall clock, with {} ms of CPU time",
            wall_limit(limit).as_millis(),
            spent.cpu.as_millis()
        ),
    }
}

/// The wall-clock time past which LibAFL's own timer ends a run, a backstop for one the monitor
/// cannot reach: a second past the monitor's wall clock, so that the monitor, which writes the
/// signature, always comes first.
#[must_use]
pub fn backstop(limit: Duration) -> Duration {
    wall_limit(limit).saturating_add(Duration::from_secs(1))
}

/// Whether a resident set of `rss_kb` is past the cap of `limit_kb` (0: no cap).
fn over_cap(rss_kb: u64, limit_kb: u64) -> bool {
    limit_kb > 0 && rss_kb > limit_kb
}

/// What one look of the monitor at a run under way finds, with `spent` what the run has spent
/// and `rss_kb` the resident set: the kind and the message of a failure, or nothing.
fn look(config: &Config, spent: Spent, rss_kb: Option<u64>) -> Option<(Kind, String)> {
    if let Some(overrun) = overrun(spent, config.timeout) {
        return Some((
            Kind::Timeout,
            timeout_message(overrun, spent, config.timeout),
        ));
    }
    let limit_kb = config.rss_limit_mb.saturating_mul(1024);
    rss_kb.filter(|rss| over_cap(*rss, limit_kb)).map(|rss| {
        (
            Kind::OutOfMemory,
            format!(
                "resident memory {} MB over the {} MB cap",
                rss / 1024,
                config.rss_limit_mb
            ),
        )
    })
}

/// Looks every `poll` at what `read` gives (what the run under way has spent and the resident
/// set, or nothing between runs) until a look finds a failure, and hands that to `on_failure`.
fn watch(
    config: &Config,
    poll: Duration,
    read: impl Fn() -> Option<(Spent, Option<u64>)>,
    on_failure: impl FnOnce(Kind, String),
) {
    loop {
        std::thread::sleep(poll);
        if let Some((spent, rss_kb)) = read()
            && let Some((kind, message)) = look(config, spent, rss_kb)
        {
            on_failure(kind, message);
            return;
        }
    }
}

/// Polls for a run past its time and for memory past the cap; either ends the process (see
/// [`finish`]).
fn monitor() {
    let Some(config) = CONFIG.get() else { return };
    watch(
        config,
        POLL,
        || spent_now().map(|spent| (spent, resident_kb())),
        |kind, message| finish(config, kind, &message),
    );
}

/// The sidecar of the input at `input`, `<dir>/<name>.json`, when it exists.
#[must_use]
pub fn sidecar_of(input: &Path) -> Option<PathBuf> {
    let name = input.file_name()?.to_str()?;
    let path = input.with_file_name(format!("{name}.json"));
    path.is_file().then_some(path)
}

/// Reads a sidecar.
#[must_use]
pub fn read(path: &Path) -> Option<Failure> {
    serde_json::from_slice(&std::fs::read(path).ok()?).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #4347: a write that did not get as far as its rename leaves nothing that lists as a crash.
    #[test]
    fn a_write_cut_off_before_its_rename_leaves_a_hidden_file_only() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let target = dir.path().join("abc.json");
        // A folder at the target: the rename fails, as if it never came.
        std::fs::create_dir(&target).expect("a folder in the way");
        replace(&target, b"{}");
        let mut left: Vec<_> = std::fs::read_dir(dir.path())
            .expect("the folder")
            .flatten()
            .map(|entry| entry.file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(left, [".abc.json.partial", "abc.json"]);
        assert!(
            crate::crashes::inputs(dir.path())
                .expect("reads")
                .is_empty()
        );
    }

    /// The input is saved with its signature, whatever failed: a panic's does not wait for LibAFL.
    #[test]
    fn a_recorded_failure_is_an_input_and_its_signature() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let config = Config {
            target: "t".to_string(),
            sink: Sink::Beside(dir.path().to_path_buf()),
            rss_limit_mb: 0,
            timeout: EXEC_TIMEOUT,
        };
        record(&config, b"input", Kind::Panic, "boom", None, None);
        let input = dir.path().join(name_of(b"input"));
        assert_eq!(std::fs::read(&input).expect("the input"), b"input");
        let sidecar = sidecar_of(&input).and_then(|path| read(&path));
        assert_eq!(sidecar.expect("its signature").message, "boom");
    }

    #[test]
    fn numbers_and_strings_do_not_split_a_bug() {
        assert_eq!(
            normalise("byte index 17 is not a char boundary; it is inside 'é' (bytes 16..18)"),
            "byte index # is not a char boundary; it is inside 'é' (bytes #..#)"
        );
        assert_eq!(
            normalise("assertion `left == right` failed\n  left: \"long input\""),
            "assertion `left == right` failed"
        );
        assert_eq!(
            normalise("got \"a \\\" b\" at 0xdeadBEEF and 7"),
            "got \"_\" at 0x# and #"
        );
        assert_eq!(normalise(&"x".repeat(500)).len(), SIGNATURE_MESSAGE);
        assert_eq!(normalise(""), "");
    }

    #[test]
    fn a_foreign_location_takes_the_first_frame_of_ours() {
        let message = "index out of bounds: the len is 3 but the index is 9";
        let own = panic_signature(message, Some("crates/opentide-kql/src/lex.rs:10:5"), None);
        assert_eq!(
            own,
            "crates/opentide-kql/src/lex.rs:10:5: index out of bounds: the len is # but the index is #"
        );
        let foreign = panic_signature(
            message,
            Some("/rustc/abc/library/core/src/slice/index.rs:1:2"),
            Some("crates/opentide-spl/src/parse.rs:4:5"),
        );
        assert!(
            foreign.starts_with("crates/opentide-spl/src/parse.rs:4:5 (in /rustc/abc/library/"),
            "{foreign}"
        );
        assert_eq!(
            panic_signature("boom", None, None),
            "unknown location: boom"
        );
    }

    #[test]
    fn the_first_own_frame_skips_the_standard_library_and_the_engine() {
        let trace = "   0: core::panicking::panic\n             at /rustc/abc/library/core/src/panicking.rs:80:5\n   1: opentide_fuzz_engine::guard::x\n             at /w/crates/opentide-fuzz-engine/src/guard.rs:1:1\n   2: opentide_kql::lex\n             at /w/crates/opentide-kql/src/lex.rs:33:9\n";
        assert_eq!(
            first_own_frame(trace).as_deref(),
            Some("crates/opentide-kql/src/lex.rs:33:9")
        );
        assert_eq!(first_own_frame("nothing"), None);
    }

    #[test]
    fn kinds_have_signatures_of_their_own() {
        let bytes = b"input";
        let timeout = Failure::new(Kind::Timeout, "slow", None, None, "t", bytes);
        let memory = Failure::new(Kind::OutOfMemory, "big", None, None, "t", bytes);
        let crash = Failure::new(Kind::Crash, "signal 11", None, None, "t", bytes);
        assert_eq!(timeout.signature, "timeout");
        assert_eq!(memory.signature, "out-of-memory");
        assert_eq!(crash.signature, "crash: signal #");
        assert_eq!(timeout.input, name_of(bytes));
        assert_eq!(timeout.size, 5);
        let json = serde_json::to_string(&timeout).expect("serialises");
        assert!(json.contains("\"kind\":\"timeout\""));
        let back: Failure = serde_json::from_str(&json).expect("reads back");
        assert_eq!(back, timeout);
    }

    #[test]
    fn the_resident_set_is_read_from_proc() {
        assert!(resident_kb().is_some_and(|kb| kb > 0));
    }

    #[test]
    fn a_sidecar_is_found_beside_its_input() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let input = dir.path().join("abc");
        std::fs::write(&input, b"x").expect("write");
        assert_eq!(sidecar_of(&input), None);
        std::fs::write(dir.path().join("abc.json"), b"{}").expect("write");
        assert_eq!(sidecar_of(&input), Some(dir.path().join("abc.json")));
        assert_eq!(read(&dir.path().join("abc.json")), None, "not a signature");
    }

    #[test]
    fn a_location_in_the_standard_library_or_a_dependency_is_foreign() {
        assert!(is_foreign("/rustc/abc/library/core/src/slice.rs:1:2"));
        assert!(is_foreign(
            "/home/u/.rustup/toolchains/x/lib/rustlib/src/library/core/a.rs:1:1"
        ));
        assert!(is_foreign(
            "/home/u/.cargo/registry/src/idx/regex-1/src/a.rs:1:1"
        ));
        assert!(is_foreign("/home/u/.cargo/git/checkouts/dep/src/a.rs:1:1"));
        assert!(!is_foreign("crates/opentide-kql/src/lex.rs:10:5"));
        // Each test alone: one marker is enough.
        assert!(is_foreign("/rustc/x.rs"));
        assert!(is_foreign("a/library/b.rs"));
        assert!(is_foreign("a/.cargo/registry/b.rs"));
        assert!(is_foreign("a/.cargo/git/b.rs"));
        assert!(!is_foreign("a/.cargo/bin/b.rs"));
    }

    #[test]
    fn our_own_location_is_the_signatures_place_even_when_a_frame_is_known() {
        let place = "crates/opentide-kql/src/lex.rs:10:5";
        assert_eq!(
            panic_signature(
                "boom 7",
                Some(place),
                Some("crates/opentide-spl/src/p.rs:1:1")
            ),
            format!("{place}: boom #")
        );
        assert_eq!(
            panic_signature("boom", None, Some("crates/opentide-spl/src/p.rs:1:1")),
            "crates/opentide-spl/src/p.rs:1:1: boom"
        );
        assert_eq!(
            panic_signature("boom", Some(place), None),
            format!("{place}: boom")
        );
    }

    #[test]
    fn a_zero_is_a_digit_unless_an_x_follows() {
        assert_eq!(normalise("got 0 and 05 and 10x"), "got # and # and #x");
        assert_eq!(normalise("0x1fz and 0xZ"), "0x#z and 0x#Z");
        assert_eq!(normalise("a0"), "a#");
        assert_eq!(normalise("x0"), "x#");
    }

    const NS: Duration = Duration::from_nanos(1);

    fn used(cpu: Duration, wall: Duration) -> Spent {
        Spent { cpu, wall }
    }

    #[test]
    fn a_run_is_past_its_cpu_time_only_past_the_limit_whatever_the_wall_clock_says() {
        let limit = Duration::from_millis(2000);
        let quick = Duration::from_millis(5);
        assert_eq!(overrun(used(Duration::ZERO, Duration::ZERO), limit), None);
        assert_eq!(
            overrun(used(Duration::from_nanos(1_999_999_999), quick), limit),
            None
        );
        assert_eq!(
            overrun(used(limit, quick), limit),
            None,
            "exactly the limit is not past it"
        );
        assert_eq!(overrun(used(limit + NS, quick), limit), Some(Overrun::Cpu));
        // #3796: 2 s of a stalled runner's wall clock with a fraction of it on the CPU.
        assert_eq!(
            overrun(used(Duration::from_millis(500), limit * 4), limit),
            None
        );
        // Past both: the CPU time is what it used.
        assert_eq!(
            overrun(used(limit + NS, wall_limit(limit) + NS), limit),
            Some(Overrun::Cpu)
        );
    }

    #[test]
    fn a_run_is_blocked_only_past_ten_times_its_limit_on_the_wall_clock() {
        let limit = Duration::from_millis(2000);
        let wall = Duration::from_secs(20);
        assert_eq!(wall_limit(limit), wall);
        assert_eq!(
            overrun(used(NS, Duration::from_nanos(19_999_999_999)), limit),
            None
        );
        assert_eq!(
            overrun(used(NS, wall), limit),
            None,
            "exactly the wall limit is not past it"
        );
        assert_eq!(overrun(used(NS, wall + NS), limit), Some(Overrun::Wall));
        assert_eq!(
            overrun(used(limit, wall + NS), limit),
            Some(Overrun::Wall),
            "the CPU limit itself is not past it"
        );
        // Another limit, another wall: ten times it.
        let small = Duration::from_millis(300);
        assert_eq!(wall_limit(small), Duration::from_secs(3));
        assert_eq!(overrun(used(NS, small * 10), small), None);
        assert_eq!(
            overrun(used(NS, small * 10 + NS), small),
            Some(Overrun::Wall)
        );
        assert_eq!(wall_limit(Duration::MAX), Duration::MAX, "saturates");
    }

    #[test]
    fn libafls_backstop_is_a_second_past_the_wall_limit() {
        assert_eq!(backstop(EXEC_TIMEOUT), Duration::from_secs(21));
        assert_eq!(backstop(Duration::from_millis(300)), Duration::from_secs(4));
        assert_eq!(backstop(Duration::MAX), Duration::MAX, "saturates");
    }

    #[test]
    fn the_default_limit_is_two_seconds_of_cpu_time() {
        assert_eq!(EXEC_TIMEOUT, Duration::from_secs(2));
        assert_eq!(EXEC_TIMEOUT.as_millis(), u128::from(EXEC_TIMEOUT_MS));
    }

    #[test]
    fn a_timeouts_message_says_which_clock_it_ran_past() {
        let limit = Duration::from_millis(2000);
        let spent = used(Duration::from_millis(37), Duration::from_secs(21));
        assert_eq!(
            timeout_message(Overrun::Cpu, spent, limit),
            "a run used more than 2000 ms of CPU time"
        );
        assert_eq!(
            timeout_message(Overrun::Wall, spent, limit),
            "a run was blocked: more than 20000 ms on the wall clock, with 37 ms of CPU time"
        );
    }

    #[test]
    fn what_a_run_spent_is_measured_from_its_marks() {
        // `started` is the start plus one: a run begun at 100 ns is marked 101.
        assert_eq!(spent(0, 5, 1_000, 1_000), None, "no run is marked");
        assert_eq!(
            spent(101, 40, 2_100, 70),
            Some(used(Duration::from_nanos(30), Duration::from_nanos(2_000)))
        );
        assert_eq!(
            spent(1, 0, 7, 9),
            Some(used(Duration::from_nanos(9), Duration::from_nanos(7))),
            "a run begun at the epoch"
        );
        assert_eq!(
            spent(101, 40, 50, 10),
            Some(used(Duration::ZERO, Duration::ZERO)),
            "clocks behind their marks have spent nothing"
        );
    }

    fn limits(timeout: Duration, rss_limit_mb: u64) -> Config {
        Config {
            target: "t".to_string(),
            sink: Sink::File(PathBuf::from("unused")),
            rss_limit_mb,
            timeout,
        }
    }

    #[test]
    fn a_look_finds_a_timeout_before_memory_and_memory_only_past_the_cap() {
        let config = limits(Duration::from_millis(100), 2);
        let calm = used(Duration::from_millis(1), Duration::from_millis(1));
        let busy = used(Duration::from_millis(100) + NS, Duration::from_millis(1));
        let stuck = used(Duration::from_millis(1), Duration::from_secs(1) + NS);
        assert_eq!(look(&config, calm, None), None);
        assert_eq!(look(&config, calm, Some(2048)), None, "at the cap");
        assert_eq!(
            look(&config, calm, Some(3 * 1024)),
            Some((
                Kind::OutOfMemory,
                "resident memory 3 MB over the 2 MB cap".to_string()
            ))
        );
        assert_eq!(
            look(&config, busy, Some(3 * 1024)),
            Some((
                Kind::Timeout,
                "a run used more than 100 ms of CPU time".to_string()
            ))
        );
        assert_eq!(
            look(&config, stuck, None),
            Some((
                Kind::Timeout,
                "a run was blocked: more than 1000 ms on the wall clock, with 1 ms of CPU time"
                    .to_string()
            ))
        );
        let uncapped = limits(Duration::from_millis(100), 0);
        assert_eq!(look(&uncapped, calm, Some(u64::MAX)), None);
    }

    #[test]
    fn the_watch_hands_on_the_first_failure_it_finds_and_stops() {
        let config = limits(Duration::from_millis(100), 0);
        let limit = config.timeout;
        // Between runs, a run under the limit, exactly at it, then one nanosecond past it.
        let readings = [
            None,
            Some((used(limit / 2, limit), None)),
            Some((used(limit, limit), None)),
            Some((used(limit + NS, limit), None)),
            Some((used(limit * 9, limit), None)),
        ];
        let reads = std::cell::Cell::new(0);
        let mut found = None;
        watch(
            &config,
            Duration::ZERO,
            || {
                let at = reads.get();
                reads.set(at + 1);
                readings[at]
            },
            |kind, message| found = Some((kind, message)),
        );
        assert_eq!(reads.get(), 4, "it stopped at the first one past the limit");
        assert_eq!(
            found,
            Some((
                Kind::Timeout,
                "a run used more than 100 ms of CPU time".to_string()
            ))
        );
    }

    /// Spins until `clock` has moved on by `by`, for at most 10 s of the wall clock.
    fn spin_until(clock: fn() -> u64, by: u64) -> u64 {
        let before = clock();
        let began = Instant::now();
        while clock().saturating_sub(before) < by && began.elapsed() < Duration::from_secs(10) {
            std::hint::spin_loop();
        }
        clock().saturating_sub(before)
    }

    #[test]
    fn the_cpu_clock_counts_every_thread_of_the_process() {
        let millisecond = 1_000_000;
        assert!(spin_until(cpu_nanos, millisecond) >= millisecond);
        // Work on another thread, with this one asleep, counts too (#2838's targets).
        let before = cpu_nanos();
        let worker = std::thread::spawn(move || spin_until(cpu_nanos, 5 * millisecond));
        let _ = worker.join();
        assert!(cpu_nanos() - before >= 5 * millisecond);
    }

    #[test]
    fn the_wall_clock_counts_from_the_epoch() {
        let before = wall_nanos();
        std::thread::sleep(Duration::from_millis(2));
        assert!(wall_nanos() - before >= 2_000_000);
    }

    #[test]
    fn memory_is_over_the_cap_only_past_it_and_a_zero_cap_is_none() {
        assert!(!over_cap(100, 100));
        assert!(over_cap(101, 100));
        assert!(!over_cap(99, 100));
        assert!(!over_cap(u64::MAX, 0));
    }

    #[test]
    fn leaving_a_run_clears_its_mark_and_entering_sets_it() {
        // Nextest runs each test in a process of its own, so no other test's run is marked here.
        leave();
        assert_eq!(STARTED.load(Ordering::Acquire), 0);
        assert_eq!(spent_now(), None, "no run, nothing spent");
        let (before, wall_before) = (cpu_nanos(), wall_nanos());
        enter(b"abc");
        let (after, wall_after) = (cpu_nanos(), wall_nanos());
        let mark = STARTED.load(Ordering::Acquire);
        assert!(
            (wall_before + 1..=wall_after + 1).contains(&mark),
            "the mark is the start plus one: {wall_before} < {mark} <= {wall_after} + 1"
        );
        let at_start = CPU_AT_START.load(Ordering::Acquire);
        assert!(
            (before..=after).contains(&at_start),
            "the CPU time at the start is the clock's then: {before} <= {at_start} <= {after}"
        );
        assert_eq!(*lock(), b"abc");
        spin_until(cpu_nanos, 1_000_000);
        let spent = spent_now().expect("a run under way has spent something");
        assert!(spent.cpu >= Duration::from_millis(1), "{spent:?}");
        assert!(spent.wall > Duration::ZERO, "{spent:?}");
        leave();
        assert_eq!(STARTED.load(Ordering::Acquire), 0, "the mark is cleared");
        assert_eq!(spent_now(), None);
    }

    #[test]
    fn a_failure_that_is_not_a_panic_names_what_it_was() {
        let panic = Failure::new(
            Kind::Panic,
            "index 9",
            Some("crates/a/src/b.rs:1:2"),
            None,
            "t",
            b"xy",
        );
        assert_eq!(panic.signature, "crates/a/src/b.rs:1:2: index #");
        assert_eq!(panic.location.as_deref(), Some("crates/a/src/b.rs:1:2"));
        assert_eq!(panic.message, "index 9");
        assert_eq!(panic.size, 2);
        assert_eq!(panic.target, "t");
    }
}
