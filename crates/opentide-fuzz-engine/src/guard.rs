//! What stands between a failing target and the loop (#2762): the signature of each
//! failure, the time limit and the memory cap.
//!
//! LibAFL's in-process handler saves the input that was running and ends the process
//! (status 55), whatever failed. This module adds what it does not say:
//!
//! - a **panic hook** that writes the panic's message and location to `<sha>.json` beside
//!   the input about to be saved (the name LibAFL gives the input, so the two sit side by
//!   side), as a [`Failure`];
//! - a **monitor thread** that polls every 25 ms for a run past [`EXEC_TIMEOUT`] and
//!   for a resident set over the cap (4 GB, read from `/proc/self/status` as libFuzzer's
//!   `-rss_limit_mb` does; not `RLIMIT_AS`, which counts the address space that thread stacks
//!   reserve), writes the signature `timeout` or `out-of-memory`, saves the input itself and
//!   ends the process with LibAFL's status (55). It cannot hand that to LibAFL's handler: the
//!   handler expects to run on the thread that runs the target, and run from this one it dies
//!   with a double crash and saves nothing.
//!
//! Inputs with one signature are one crash: [`Failure::signature`] is the grouping key,
//! built to be the same for the same bug on different inputs (see [`normalise`]).

use libafl::inputs::{BytesInput, Input};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard, OnceLock};
use std::time::{Duration, Instant};

/// A run longer than this is a timeout, and an objective like a crash.
pub const EXEC_TIMEOUT: Duration = Duration::from_secs(2);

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
    /// A run past [`EXEC_TIMEOUT`].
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
    /// How long one run may take.
    pub timeout: Duration,
}

static CONFIG: OnceLock<Config> = OnceLock::new();

/// The bytes the target is running on, for the signature of what it does to them.
static CURRENT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// When the run began, in milliseconds past [`epoch`] plus one; 0 while no run is going.
static STARTED: AtomicU64 = AtomicU64::new(0);

fn epoch() -> Instant {
    static EPOCH: OnceLock<Instant> = OnceLock::new();
    *EPOCH.get_or_init(Instant::now)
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
    let now = u64::try_from(epoch().elapsed().as_millis()).unwrap_or(u64::MAX - 1);
    STARTED.store(now + 1, Ordering::Release);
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
    let partial = path.with_extension("partial");
    if std::fs::write(&partial, text).is_ok() {
        let _ = std::fs::rename(&partial, &path);
    }
}

/// Records a failure of the run now going.
fn record(
    config: &Config,
    kind: Kind,
    message: &str,
    location: Option<&str>,
    origin: Option<&str>,
) {
    let bytes = lock().clone();
    let signature = Failure::new(kind, message, location, origin, &config.target, &bytes);
    write(config, &signature);
}

/// Ends the process after a limit was hit, the way the in-process handler would: the input is
/// saved beside its signature and the status is 55. A probe has no folder to save to, and aborts.
fn finish(config: &Config) -> ! {
    if let Sink::Beside(dir) = &config.sink {
        let bytes = lock().clone();
        let path = dir.join(name_of(&bytes));
        let partial = dir.join(format!(".{}.partial", name_of(&bytes)));
        if std::fs::write(&partial, &bytes).is_ok() {
            let _ = std::fs::rename(&partial, &path);
        }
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
            record(
                config,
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

/// Whether a run marked at `started` (see [`STARTED`]: its start in milliseconds, plus one) has
/// taken longer than `timeout` by `now`, in milliseconds past [`epoch`].
fn timed_out(now: u64, started: u64, timeout: Duration) -> bool {
    Duration::from_millis(now.saturating_sub(started - 1)) > timeout
}

/// Whether a resident set of `rss_kb` is past the cap of `limit_kb` (0: no cap).
fn over_cap(rss_kb: u64, limit_kb: u64) -> bool {
    limit_kb > 0 && rss_kb > limit_kb
}

/// Polls for a run past its time and for memory past the cap; either ends the process (see
/// [`finish`]).
fn monitor() {
    let Some(config) = CONFIG.get() else { return };
    let limit_kb = config.rss_limit_mb.saturating_mul(1024);
    loop {
        std::thread::sleep(POLL);
        let started = STARTED.load(Ordering::Acquire);
        if started == 0 {
            continue;
        }
        let now = u64::try_from(epoch().elapsed().as_millis()).unwrap_or(u64::MAX);
        if timed_out(now, started, config.timeout) {
            record(
                config,
                Kind::Timeout,
                &format!("a run took more than {} ms", config.timeout.as_millis()),
                None,
                None,
            );
            finish(config);
        }
        if let Some(rss) = resident_kb()
            && over_cap(rss, limit_kb)
        {
            record(
                config,
                Kind::OutOfMemory,
                &format!(
                    "resident memory {} MB over the {} MB cap",
                    rss / 1024,
                    config.rss_limit_mb
                ),
                None,
                None,
            );
            finish(config);
        }
    }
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

    #[test]
    fn a_run_is_timed_out_only_past_the_limit() {
        let limit = Duration::from_millis(2000);
        // `started` is the start plus one, so a run begun at 100 ms is marked 101.
        assert!(!timed_out(100, 101, limit));
        assert!(
            !timed_out(2100, 101, limit),
            "exactly the limit is not past it"
        );
        assert!(timed_out(2101, 101, limit));
        assert!(!timed_out(2099, 101, limit));
        assert!(timed_out(10_000, 1, limit));
        assert!(
            !timed_out(0, 101, limit),
            "a clock behind the start is not a timeout"
        );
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
        enter(b"abc");
        assert_ne!(STARTED.load(Ordering::Acquire), 0, "a run is marked");
        assert_eq!(*lock(), b"abc");
        leave();
        assert_eq!(STARTED.load(Ordering::Acquire), 0, "the mark is cleared");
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
