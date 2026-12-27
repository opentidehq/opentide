//! The run's tests: the framework's behaviours through `run` and `dispatch`.

use super::*;
#[test]
fn a_reports_detail_and_advice_are_its_note_and_help() {
    let mut outcome = Outcome::failed("tui", ExitCode::Usage, Failure::new("x", "m"));
    assert_eq!(data_text(&outcome.data, "advice"), None);
    outcome
        .data
        .insert("advice".into(), crate::json::Json::str("do this"));
    outcome
        .data
        .insert("detail".into(), crate::json::Json::Int(1));
    assert_eq!(
        data_text(&outcome.data, "advice").as_deref(),
        Some("do this")
    );
    // Only a string is a line to print.
    assert_eq!(data_text(&outcome.data, "detail"), None);
}

/// Counts its drops, to tell a freed value from a leaked one.
struct Counted(std::rc::Rc<std::cell::Cell<u32>>);
impl Drop for Counted {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn release_frees_unless_the_process_ends() {
    let drops = std::rc::Rc::new(std::cell::Cell::new(0));
    release_when(Counted(drops.clone()), false);
    assert_eq!(
        drops.get(),
        1,
        "a run inside a host process frees what it built"
    );
    release_when(Counted(drops.clone()), true);
    assert_eq!(drops.get(), 1, "the binary leaves it to the exit");
}

#[test]
fn a_run_in_process_frees_what_it_releases() {
    // Only `exit` (the binary) sets the switch: `main` and `run`, which
    // the Python package calls in its own process, never leak.
    assert!(!PROCESS_ENDS.load(Ordering::Relaxed));
    let drops = std::rc::Rc::new(std::cell::Cell::new(0));
    release(Counted(drops.clone()));
    assert_eq!(drops.get(), 1);
}

#[test]
fn framework_utc_dates() {
    let at = |secs: u64, micros: u64| {
        utc_at(std::time::UNIX_EPOCH + Duration::from_secs(secs) + Duration::from_micros(micros))
    };
    assert_eq!(
        at(0, 0),
        (
            "1970-01-01T00:00:00Z".into(),
            "19700101T000000000000Z".into(),
            "00:00:00".into()
        )
    );
    assert_eq!(
        at(1_794_219_072, 123_456),
        (
            "2026-11-09T10:11:12Z".into(),
            "20261109T101112123456Z".into(),
            "10:11:12".into()
        )
    );
    assert_eq!(at(951_782_400, 0).0, "2000-02-29T00:00:00Z");
    let (iso, stamp, clock) = utc_now();
    assert_eq!(iso.len(), 20);
    assert_eq!(stamp.len(), 22);
    assert_eq!(clock.len(), 8);
}

/// The strings humantime gives for the instants where a hand-written
/// calendar goes wrong.
#[test]
fn framework_utc_stamps_at_calendar_edges() {
    let after = |secs: u64, micros: u64| {
        utc_at(std::time::UNIX_EPOCH + Duration::from_secs(secs) + Duration::from_micros(micros))
    };
    let before = |secs: u64| utc_at(std::time::UNIX_EPOCH - Duration::from_secs(secs));
    let table = [
        // 1900 is not a leap year: the day after the 28th is 1 March.
        (
            before(2_203_891_201),
            "1900-02-28T23:59:59Z",
            "19000228T235959000000Z",
        ),
        (
            before(2_203_891_200),
            "1900-03-01T00:00:00Z",
            "19000301T000000000000Z",
        ),
        // The second before 1970.
        (before(1), "1969-12-31T23:59:59Z", "19691231T235959000000Z"),
        (
            after(1_709_210_096, 789_012),
            "2024-02-29T12:34:56Z",
            "20240229T123456789012Z",
        ),
        // 2100 is not a leap year either.
        (
            after(4_107_542_399, 0),
            "2100-02-28T23:59:59Z",
            "21000228T235959000000Z",
        ),
        (
            after(4_107_542_400, 0),
            "2100-03-01T00:00:00Z",
            "21000301T000000000000Z",
        ),
        // A year-end rollover.
        (
            after(1_798_761_599, 999_999),
            "2026-12-31T23:59:59Z",
            "20261231T235959999999Z",
        ),
        (
            after(1_798_761_600, 0),
            "2027-01-01T00:00:00Z",
            "20270101T000000000000Z",
        ),
    ];
    for ((iso, stamp, clock), want_iso, want_stamp) in table {
        assert_eq!((iso.as_str(), stamp.as_str()), (want_iso, want_stamp));
        assert_eq!(Some(clock.as_str()), want_iso.get(11..19));
    }
}

/// jiff ends at `9999-12-30T22:00:00.999999999Z`: a moment past it (or
/// before its start) stops there instead of becoming 1970.
#[test]
fn framework_utc_stamps_stop_at_the_end_of_jiffs_range() {
    let last = 253_402_207_200;
    let (iso, stamp, _) = utc_at(std::time::UNIX_EPOCH + Duration::from_secs(last));
    assert_eq!(iso, "9999-12-30T22:00:00Z");
    assert_eq!(stamp, "99991230T220000000000Z");
    let past = utc_at(std::time::UNIX_EPOCH + Duration::from_secs(last + 1));
    assert_eq!(past.0, "9999-12-30T22:00:00Z");
    assert_eq!(past.1, "99991230T220000999999Z");
    // Before jiff's start (year -9999). Windows' SystemTime begins in
    // 1601, so there no such moment exists to stop.
    let before = std::time::UNIX_EPOCH.checked_sub(Duration::from_secs(377_705_023_202));
    assert!(
        before.is_some() || cfg!(windows),
        "only Windows starts after -9999"
    );
    if let Some(before) = before {
        assert_eq!(
            utc_at(before),
            utc_at(std::time::UNIX_EPOCH - Duration::from_secs(377_705_023_201))
        );
    }
}

#[test]
fn framework_command_words_and_late_global_flags() {
    let root = catalog::root();
    let words = |text: &str| {
        let args: Vec<String> = text.split_whitespace().map(str::to_owned).collect();
        command_words(&root, &args).join(" ")
    };
    assert_eq!(words("generate docs rules --x"), "generate docs rules");
    assert_eq!(words("explain invalid_ref"), "explain");
    assert_eq!(words("--json validate --json query"), "validate query");
    assert_eq!(words("--repo r mcp start --x"), "mcp start");
    assert_eq!(words("valdiate"), "");
    // A global flag after a usage error, or after `generate`'s phases,
    // still counts; after `--` it does not.
    for line in [
        "valdiate --json",
        "validate --bogus --json",
        "generate docs --json",
    ] {
        assert!(globals_of(&root, line, &Env::default()).json, "{line}");
    }
    assert!(!globals_of(&root, "explain -- --json", &Env::default()).json);
}

#[test]
fn framework_globals_read_root_options_and_global_flags() {
    let root = catalog::root();
    let args: Vec<String> = "--repo r --proxy=http://p --debug -V --data d validate --quiet"
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    let globals = globals(&args, &lenient_matches(&root, &args), &Env::default());
    assert_eq!(globals.repo.as_deref(), Some("r"));
    assert_eq!(globals.proxy.as_deref(), Some("http://p"));
    // `--quiet` is global: after the command too.
    assert!(globals.debug && globals.version && globals.quiet);
    let env = Env::from_pairs([("OPENTIDE_PROXY", "http://e")]);
    assert_eq!(
        globals_of(&root, "validate", &env).proxy.as_deref(),
        Some("http://e")
    );
}

#[derive(Clone, Default)]
struct Buffer(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);

impl Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

struct Ran {
    code: i32,
    stdout: String,
    stderr: String,
}

fn host(tty: bool, sink: &Buffer) -> Host {
    Host {
        version: "9.9.9".into(),
        stdout_tty: tty,
        stderr_tty: tty,
        log_sink: std::sync::Arc::new(std::sync::Mutex::new(sink.clone())),
        cwd: None,
        width: None,
        interrupt: Interrupt::default(),
    }
}

fn ran(
    line: &str,
    pairs: &[(&str, &str)],
    tty: bool,
    command: impl FnOnce(&Run<'_>, &mut dyn Write, &mut dyn Write) -> CommandResult,
) -> Ran {
    let argv: Vec<String> = line.split_whitespace().map(str::to_owned).collect();
    let env = Env::from_pairs(pairs.iter().copied());
    let err = Buffer::default();
    let mut out = Vec::new();
    let code = run_with(
        &argv,
        &env,
        &host(tty, &err),
        &mut out,
        &mut err.clone(),
        command,
    );
    let stderr = String::from_utf8(err.0.lock().unwrap().clone()).unwrap();
    Ran {
        code,
        stdout: String::from_utf8(out).unwrap(),
        stderr,
    }
}

fn dispatched(line: &str, pairs: &[(&str, &str)], tty: bool) -> Ran {
    ran(
        line,
        pairs,
        tty,
        |run, out, err| Ok(run.dispatch(out, err)?),
    )
}

/// `line` dispatched at a terminal of `width` columns.
fn dispatched_at(line: &str, pairs: &[(&str, &str)], width: usize) -> Ran {
    let argv: Vec<String> = line.split_whitespace().map(str::to_owned).collect();
    let env = Env::from_pairs(pairs.iter().copied());
    let err = Buffer::default();
    let mut out = Vec::new();
    let mut host = host(true, &err);
    host.width = Some(width);
    let code = run_with(
        &argv,
        &env,
        &host,
        &mut out,
        &mut err.clone(),
        |run, out, err| Ok(run.dispatch(out, err)?),
    );
    let stderr = String::from_utf8(err.0.lock().unwrap().clone()).unwrap();
    Ran {
        code,
        stdout: String::from_utf8(out).unwrap(),
        stderr,
    }
}

#[test]
fn framework_usage_error_in_the_text_modes_is_clap_rendering() {
    let word = "--an-option-whose-name-is-wider-than-the-terminal";
    let line = format!("validate {word}");
    for (mode, colour) in [("plain", Colour::Mono), ("human", Colour::Full)] {
        let result = dispatched_at(&line, &[("OPENTIDE_OUTPUT", mode)], 30);
        assert_eq!(result.code, USAGE_EXIT_CODE, "{mode}");
        // A word is never split: the option stays whole on its row.
        assert!(result.stderr.contains(word), "{mode}: {}", result.stderr);
        // clap's error, styled only in `human` mode.
        assert!(
            result.stderr.starts_with("error: ") || result.stderr.starts_with('\u{1b}'),
            "{mode}: {}",
            result.stderr
        );
        assert_eq!(
            result.stderr.contains('\u{1b}'),
            colour == Colour::Full,
            "{mode}: {}",
            result.stderr
        );
    }
    // The agent tip, as the outcome renderer writes it.
    let result = dispatched_at(&line, &[("AI_AGENT", "a")], 30);
    assert!(
        result
            .stderr
            .ends_with("tip: add --json for machine-readable output\n"),
        "{}",
        result.stderr
    );
}

const MODES: &[(&str, &[(&str, &str)])] = &[
    ("x", &[("OPENTIDE_OUTPUT", "human")]),
    ("x", &[]),
    ("--json x", &[]),
    ("x", &[("AI_AGENT", "a")]),
    ("mcp start", &[]),
];

#[test]
fn framework_logging_never_writes_stdout_and_follows_the_mode() {
    for (line, pairs) in MODES {
        for debug in [false, true] {
            let line = if debug {
                format!("--debug {line}")
            } else {
                (*line).to_owned()
            };
            let result = ran(&line, pairs, true, |_, _, _| {
                tracing::debug!(path = "x", "registry_loaded");
                tracing::warn!("tenant_targets_failed");
                Ok(0)
            });
            assert_eq!(result.stdout, "", "{line}");
            // `--json` writes its log lines as JSON objects, on stderr:
            // stdout stays empty.
            let (warned, loaded) = if line.contains("--json") {
                (
                    "\"event\":\"tenant_targets_failed\",\"level\":\"warning\"",
                    "{\"path\":\"x\",\"event\":\"registry_loaded\",\"level\":\"debug\"",
                )
            } else {
                (
                    "warning: Tenant targets failed",
                    "Registry loaded · path: x",
                )
            };
            // The same words with colours or without.
            let stderr = anstream::adapter::strip_str(&result.stderr).to_string();
            assert!(stderr.contains(warned), "{line}: {}", result.stderr);
            assert_eq!(stderr.contains(loaded), debug, "{line}");
        }
    }
    let quiet = ran("--quiet x", &[], false, |_, _, _| {
        tracing::warn!("hidden");
        tracing::error!("shown");
        Ok(0)
    });
    assert_eq!(quiet.stderr, "error: Shown\n");
    // OPENTIDE_DEBUG and a boolean DEBUG turn debug on; DEBUG='*' does not.
    for (pairs, shown) in [
        (&[("OPENTIDE_DEBUG", "1")][..], true),
        (&[("DEBUG", "true")][..], true),
        (&[("DEBUG", "*")][..], false),
    ] {
        let result = ran("x", pairs, false, |_, _, _| {
            tracing::debug!("seen");
            Ok(0)
        });
        assert_eq!(result.stderr.contains("debug: Seen"), shown, "{pairs:?}");
    }
}

/// A panic on a worker thread, handed back with [`catch_panic`] and
/// raised again on the command's thread, keeps the worker's location and
/// backtrace in the crash report (#1998): the hook's record is the
/// worker's own, which `resume_unwind` alone would lose.
#[test]
fn a_worker_threads_panic_keeps_its_trace_in_the_crash_report() {
    // The hook records as the binary's does, after printing as the test
    // harness's does (the other tests' failures stay visible).
    static HOOKED: std::sync::Once = std::sync::Once::new();
    HOOKED.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            record_panic(info);
            previous(info);
        }));
    });
    let crashed = ran(
        "--debug validate",
        &[("XDG_STATE_HOME", "relative")],
        false,
        |_, _, _| {
            let caught = std::thread::scope(|scope| {
                scope
                    .spawn(|| catch_panic(|| -> i32 { panic!("worker boom") }))
                    .join()
                    .unwrap()
            });
            match caught {
                Ok(code) => Ok(code),
                Err(caught) => caught.resume(),
            }
        },
    );
    assert_eq!(crashed.code, 1);
    assert!(
        crashed.stderr.starts_with("panic: worker boom\n"),
        "{}",
        crashed.stderr
    );
    // `file!()` spells the path with the separator of the system that
    // built it (`src\app\tests.rs` on Windows).
    assert!(
        crashed
            .stderr
            .replace('\\', "/")
            .contains("src/app/tests.rs:"),
        "{}",
        crashed.stderr
    );
}

/// A panic raised again without a record of its own clears this
/// thread's record (#1998): a stale record of an earlier, swallowed
/// panic never stands in for it in the crash report.
#[test]
fn a_panic_resumed_without_a_record_clears_the_stale_one() {
    LAST_PANIC.with(|last| {
        *last.borrow_mut() = Some(Recorded {
            message: "an earlier panic".into(),
            location: String::new(),
            backtrace: std::backtrace::Backtrace::disabled(),
        });
    });
    let resumed = std::panic::catch_unwind(|| {
        CaughtPanic::from_payload(Box::new("another thread's panic")).resume()
    });
    assert!(resumed.is_err());
    assert!(LAST_PANIC.with(|last| last.borrow().is_none()));
}

#[test]
fn framework_crash_from_a_panic_and_from_an_error_report_the_same() {
    let state = std::env::temp_dir().join(format!("opentide-cli-app-crash-{}", std::process::id()));
    let state_text = state.display().to_string();
    // The state directory on every platform: XDG on Linux, under HOME on
    // macOS, LOCALAPPDATA on Windows.
    let pairs = [
        ("XDG_STATE_HOME", state_text.as_str()),
        ("HOME", state_text.as_str()),
        ("USERPROFILE", state_text.as_str()),
        ("LOCALAPPDATA", state_text.as_str()),
        ("API_TOKEN", "s3cr3t-value"),
    ];
    let panicked = ran(
        "--json validate --token s3cr3t-value",
        &pairs,
        false,
        |_, _, _| panic!("boom with s3cr3t-value inside"),
    );
    assert_eq!(panicked.code, 1);
    let stderr_first = panicked.stderr.lines().next().unwrap();
    assert_eq!(stderr_first, "error[internal]: panic: boom with *** inside");
    assert!(
        panicked
            .stderr
            .contains("  note: crash log, with credentials and tenant names redacted: ")
    );
    assert!(panicked.stderr.contains("  help: this is a bug in opentide; report it: https://github.com/opentidehq/opentide/issues/new?title=Crash+in+opentide+validate&body="));
    assert!(
        panicked
            .stderr
            .ends_with("  help: add --debug to see the traceback\n")
    );
    let document = crate::json::Json::parse(&panicked.stdout).unwrap();
    assert_eq!(
        document.get("command"),
        Some(&crate::json::Json::str("validate"))
    );
    let failure = document.get("failure").unwrap();
    assert_eq!(
        failure.get("code"),
        Some(&crate::json::Json::str("internal"))
    );
    let crate::json::Json::Str(log) = failure.get("crash_log").unwrap() else {
        panic!("no crash log")
    };
    let text = std::fs::read_to_string(log).unwrap();
    assert!(text.starts_with("opentide crash log\n\ntime: "));
    assert!(
        text.contains("arguments: --json validate --token '***'")
            || text.contains("arguments: --json validate --token ***")
    );
    assert!(!text.contains("s3cr3t-value"), "{text}");
    assert!(text.contains("output mode: json"));

    let failed = ran("--json validate", &pairs, false, |_, _, _| {
        Err(Box::new(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            "gone",
        )))
    });
    assert_eq!(failed.code, 1);
    assert_eq!(
        failed.stderr.lines().next().unwrap(),
        "error[internal]: Error: gone"
    );
    assert!(failed.stdout.contains("\"code\":\"internal\""));

    // --debug prints the trace first; mcp mode never writes stdout; no
    // home means no log, said so.
    let debug = ran(
        "--debug mcp start",
        &[("XDG_STATE_HOME", "relative")],
        false,
        |_, _, _| Err("plain".into()),
    );
    assert_eq!(debug.stdout, "");
    assert!(
        debug.stderr.starts_with("Error: plain\n"),
        "{}",
        debug.stderr
    );
    assert!(
        debug
            .stderr
            .contains("  note: no crash log written: no home directory to keep crash logs in")
    );
    assert!(!debug.stderr.contains("add --debug"));
    // A person at a terminal clicks a short link.
    let human = ran(
        "x",
        &[("OPENTIDE_OUTPUT", "human"), ("HOME", "/nonexistent/x")],
        true,
        |_, _, _| Err("e".into()),
    );
    assert!(
        human
            .stderr
            .contains("\u{1b}]8;;https://github.com/opentidehq/opentide/issues/new?")
    );
    let _ = std::fs::remove_dir_all(&state);
}

#[test]
fn framework_interrupt_first_tells_the_jobs_second_exits_130() {
    let interrupt = Interrupt::default();
    let mut err = Vec::new();
    // The first Ctrl-C only tells the jobs: the run reports it.
    assert_eq!(on_interrupt(&interrupt, &mut err), None);
    assert!(interrupt.requested());
    assert!(err.is_empty());
    // The second ends the process now, with the one line.
    assert_eq!(on_interrupt(&interrupt, &mut err), Some(130));
    assert_eq!(err, b"error: interrupted\n");
    // Reported once, whoever reports it first.
    assert_eq!(interrupt.report(&mut err), 130);
    assert_eq!(err, b"error: interrupted\n");
}

#[test]
fn framework_interrupt_a_run_that_stops_at_once_exits_130_on_the_first() {
    let interrupt = Interrupt::default();
    interrupt.stop_at_once();
    let mut err = Vec::new();
    assert_eq!(on_interrupt(&interrupt, &mut err), Some(130));
    assert_eq!(err, b"error: interrupted\n");
}

/// Runs `test` on a thread of its own and fails if it has not finished
/// within `limit`: a test that would hang (a server reading the test
/// process's own stdin, which `cargo test` leaves open) fails fast
/// instead of holding the run.
fn within(limit: std::time::Duration, test: impl FnOnce() + Send + 'static) {
    let (done, finished) = std::sync::mpsc::channel();
    let thread = std::thread::spawn(move || {
        test();
        let _ignored = done.send(());
    });
    match finished.recv_timeout(limit) {
        Ok(()) => thread.join().unwrap(),
        // The test panicked: its panic is the failure.
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
            std::panic::resume_unwind(thread.join().unwrap_err());
        }
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
            panic!("the test did not finish within {limit:?}");
        }
    }
}

#[test]
fn framework_interrupt_lets_a_polling_job_clean_up_and_prints_no_document() {
    within(
        Duration::from_secs(60),
        framework_interrupt_lets_a_polling_job_clean_up,
    );
}

fn framework_interrupt_lets_a_polling_job_clean_up() {
    // `mcp start` and `serve` serve stdio until the client closes stdin:
    // dispatched after the Ctrl-C, they do not start.
    for line in ["--json commands", "commands", "mcp start", "serve"] {
        let cleaned = std::cell::Cell::new(false);
        let result = ran(line, &[], false, |run, out, err| {
            // Ctrl-C while the job runs: it polls, stops and cleans up.
            assert_eq!(on_interrupt(&run.host.interrupt, &mut Vec::new()), None);
            for _ in 0..3 {
                if run.interrupted() {
                    cleaned.set(true);
                    break;
                }
            }
            Ok(run.dispatch(out, err)?)
        });
        assert!(cleaned.get(), "{line}");
        assert_eq!(result.code, 130, "{line}");
        assert_eq!(result.stdout, "", "{line}");
        assert_eq!(result.stderr, "error: interrupted\n", "{line}");
    }
    // A job that fails on its way out is still an interrupt, not a crash.
    let failed = ran("--json validate", &[], false, |run, _, _| {
        run.host.interrupt.request();
        Err("cancelled".into())
    });
    assert_eq!(
        (failed.code, failed.stdout.as_str(), failed.stderr.as_str()),
        (130, "", "error: interrupted\n")
    );
}

/// A stream whose every write fails with `kind`.
struct Failing(std::io::ErrorKind);

impl Write for Failing {
    fn write(&mut self, _bytes: &[u8]) -> std::io::Result<usize> {
        Err(std::io::Error::from(self.0))
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Err(std::io::Error::from(self.0))
    }
}

fn into_failing(line: &str, kind: std::io::ErrorKind) -> (i32, String) {
    let argv: Vec<String> = line.split_whitespace().map(str::to_owned).collect();
    let sink = Buffer::default();
    let state = std::env::temp_dir().join(format!(
        "opentide-cli-write-{}-{}",
        std::process::id(),
        line.len()
    ));
    let state_text = state.display().to_string();
    let env = Env::from_pairs([
        ("XDG_STATE_HOME", state_text.as_str()),
        ("HOME", state_text.as_str()),
        ("USERPROFILE", state_text.as_str()),
        ("LOCALAPPDATA", state_text.as_str()),
    ]);
    let code = run(
        &argv,
        &env,
        &host(false, &sink),
        &mut Failing(kind),
        &mut sink.clone(),
    );
    let _ = std::fs::remove_dir_all(&state);
    let stderr = String::from_utf8(sink.0.lock().unwrap().clone()).unwrap();
    (code, stderr)
}

#[test]
fn framework_a_lost_document_is_a_failure_not_success() {
    // `opentide --json commands > /dev/full`: the document is lost, so
    // the run fails as an internal error (exit 1), as the CLI always has.
    for line in [
        "--json commands",
        "commands",
        "--version",
        "--json validate",
    ] {
        let (code, stderr) = into_failing(line, std::io::ErrorKind::StorageFull);
        assert_eq!(code, 1, "{line}");
        assert!(stderr.starts_with("error[internal]: "), "{line}: {stderr}");
    }
    // Help on a full disk too.
    let (code, _) = into_failing("validate --help", std::io::ErrorKind::StorageFull);
    assert_eq!(code, 1);
    // The reader went away: exit 1, quietly.
    let (code, stderr) = into_failing("--json commands", std::io::ErrorKind::BrokenPipe);
    assert_eq!((code, stderr.as_str()), (1, ""));
}

/// `line`, whose command no handler answers (a path taken out of the
/// dispatcher): an internal error.
fn unhandled_run(line: &str) -> Ran {
    ran(line, &[], false, |run, out, err| {
        Ok(run.emit(&unhandled("query"), &[], out, err)?)
    })
}

#[test]
fn the_version_answers_alone_as_dispatch_answers_it() {
    for flag in ["--version", "-V"] {
        let dispatched = dispatched(flag, &[], false);
        assert_eq!(dispatched.code, 0);
        assert_eq!(
            version_only(&[flag.to_owned()], "9.9.9").as_deref(),
            Some(dispatched.stdout.as_str()),
            "{flag}"
        );
    }
    assert_eq!(
        version_only(&["--version".into(), "info".into()], "9.9.9"),
        None
    );
    assert_eq!(
        version_only(&["--json".into(), "--version".into()], "9.9.9"),
        None
    );
    assert_eq!(version_only(&[], "9.9.9"), None);
}

/// The version is plain text even with `--json` (`docs/cli/global-options.md`)
/// and answers before the rest of the line is checked: a word no command is,
/// or a bundle of `V`s ending in a letter no flag is, after the flag. The
/// `cli` fuzz target holds `--json` runs to this (#3706, #3795).
#[test]
fn the_version_answers_in_plain_text_under_json_whatever_follows_the_flag() {
    for line in [
        "--json --version",
        "--json -V",
        "-V nosuch --json",
        "-VVVx --json",
        "--json -V validate --nosuch",
    ] {
        let run = dispatched(line, &[], false);
        assert_eq!(
            (run.code, run.stdout.as_str(), run.stderr.as_str()),
            (0, "opentide 9.9.9\n", ""),
            "{line}"
        );
    }
    // Without the flag, the same words are the usage error's document.
    let refused = dispatched("nosuch --json", &[], false);
    assert_eq!(refused.code, USAGE_EXIT_CODE);
    assert!(
        refused.stdout.starts_with('{')
            && refused
                .stdout
                .contains("\"code\":\"usage_unknown_command\""),
        "{}",
        refused.stdout
    );
}

#[test]
fn framework_root_version_help_and_refusals() {
    let version = dispatched("--version", &[], false);
    assert_eq!(
        (version.code, version.stdout.as_str()),
        (0, "opentide 9.9.9\n")
    );
    assert_eq!(
        dispatched("-V commands", &[], false).stdout,
        "opentide 9.9.9\n"
    );
    let bare = dispatched("", &[], false);
    assert_eq!(bare.code, 0);
    assert!(bare.stdout.contains("Usage: opentide"), "{}", bare.stdout);
    let help = dispatched("validate query --help", &[], true);
    assert_eq!(help.code, 0);
    assert!(
        help.stdout.contains("opentide validate query"),
        "{}",
        help.stdout
    );
    let json = unhandled_run("--json query --platform x q");
    assert_eq!(json.code, 1);
    assert!(json.stdout.contains("\"code\":\"internal\""));
    let plain = unhandled_run("query --platform x q");
    assert_eq!(
        plain.stderr,
        "error: opentide query has no implementation: this is a bug in opentide\n"
    );
    let sysdig = dispatched("query --platform sysdig q", &[], false);
    assert_eq!(sysdig.code, 2);
    assert_eq!(sysdig.stderr, "error: sysdig has no query runner\n");
    let file = std::env::temp_dir().join(format!("opentide-cli-not-a-dir-{}", std::process::id()));
    std::fs::write(&file, "x").unwrap();
    let line = format!("--repo {} validate", file.display());
    let not_dir = dispatched(&line, &[], false);
    assert!(
        not_dir.stderr.starts_with("error: --repo "),
        "{}",
        not_dir.stderr
    );
    assert!(not_dir.stderr.contains(" is not a directory\n"));
    // `setup` creates the repository: a missing --repo is no error there.
    assert!(
        !dispatched("--repo nowhere-at-all setup", &[], false)
            .stderr
            .contains("does not exist")
    );
    std::fs::remove_file(&file).unwrap();
}

#[test]
fn framework_json_indentation_and_one_trailing_newline() {
    let compact = dispatched("--json commands", &[], false);
    assert!(compact.stdout.starts_with("{\"program\""));
    let indented = dispatched("--json commands", &[], true);
    assert!(indented.stdout.starts_with("{\n  \"program\""));
    let forced = dispatched("--json commands", &[("OPENTIDE_JSON_INDENT", "0")], true);
    assert!(forced.stdout.starts_with("{\"program\""));
    for result in [compact, indented, forced] {
        assert!(result.stdout.ends_with("}\n") && !result.stdout.ends_with("\n\n"));
    }
}

#[test]
fn framework_redaction_fuzzed_secrets_never_reach_output_logs_or_crash_logs() {
    let root =
        std::env::temp_dir().join(format!("opentide-cli-redact-fuzz-{}", std::process::id()));
    let mut state: u64 = 0xD1B5_4A32_D192_ED03;
    let mut next = move || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545_F491_4F6C_DD1D)
    };
    // Quotes, backslashes and non-ASCII too: a secret must be redacted
    // as written, before JSON or Debug escapes it.
    let alphabet: Vec<char> =
        "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_.~!$%^*+\"\\éü日"
            .chars()
            .collect();
    for round in 0..60 {
        let (secret_length, password_length) = (next() % 24, next() % 16);
        let mut word = |length: u64| -> String {
            (0..8 + length)
                .map(|_| alphabet[usize::try_from(next()).unwrap() % alphabet.len()])
                .collect()
        };
        let secret = format!("S{}", word(secret_length));
        let password = format!("P{}", word(password_length)).replace(['@', '/', '?', '#'], "x");
        let tenant = format!("tenant-{}", word(4)).replace(['"', '\\', 'é', 'ü', '日'], "t");
        let host = format!(
            "{}.example",
            word(3).to_lowercase().replace(
                [
                    '.', '~', '!', '$', '%', '^', '*', '+', '_', '"', '\\', 'é', 'ü', '日'
                ],
                "a",
            )
        );
        let workspace = root.join(round.to_string());
        let platforms = workspace.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("splunk.toml"),
            format!("[[tenants]]\nname = \"{tenant}\"\nurl = \"https://{host}:8089\"\ntoken = \"$SPLUNK_TOKEN\"\n"),
        )
        .unwrap();
        let state_home = workspace.join("state").display().to_string();
        let repo = workspace.display().to_string();
        let proxy = format!("http://user:{password}@proxy.local:3128");
        // Every other round logs JSON lines (OPENTIDE_LOG_JSON=1).
        let log_json = if round % 2 == 0 { "1" } else { "0" };
        let pairs = [
            ("OPENTIDE_LOG_JSON", log_json),
            ("SPLUNK_TOKEN", secret.as_str()),
            ("HTTPS_PROXY", proxy.as_str()),
            ("XDG_STATE_HOME", state_home.as_str()),
            ("HOME", state_home.as_str()),
            ("USERPROFILE", state_home.as_str()),
            ("LOCALAPPDATA", state_home.as_str()),
        ];
        let line = format!("--debug --json --repo {repo} validate --api-key {secret}");
        let leak = format!(
            "token={secret} proxy {proxy} on {tenant} at {host} Authorization: Bearer {secret}"
        );
        let result = ran(&line, &pairs, false, |_, _, _| {
            tracing::warn!(detail = leak.as_str(), "request_failed");
            tracing::warn!(detail = ?leak, "debug_field");
            // Alone, with no key or scheme a pattern would catch.
            tracing::warn!(detail = secret.as_str(), "secret_alone");
            tracing::warn!(detail = ?secret, "secret_debug");
            tracing::debug!("{}", leak);
            panic!("{leak}")
        });
        let crate::json::Json::Str(log) = crate::json::Json::parse(&result.stdout)
            .unwrap()
            .get("failure")
            .and_then(|failure| failure.get("crash_log"))
            .cloned()
            .unwrap()
        else {
            panic!("no crash log")
        };
        let crash_log = std::fs::read_to_string(log).unwrap();
        for (name, text) in [
            ("stdout", &result.stdout),
            ("stderr", &result.stderr),
            ("crash log", &crash_log),
        ] {
            // The log lines on stderr name the tenant (#3415); the output and
            // the crash log do not.
            let tenant = (name != "stderr").then_some(&tenant);
            for value in [Some(&secret), Some(&password), tenant, Some(&host)]
                .into_iter()
                .flatten()
            {
                // As written, and as JSON or `{:?}` escapes it.
                let escaped = value.escape_debug().to_string();
                assert!(
                    !text.contains(value.as_str()) && !text.contains(escaped.as_str()),
                    "round {round}: {value} in the {name}:\n{text}"
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn framework_repeated_flags_run_as_once_and_the_last_value_wins() {
    let once = dispatched("--json commands", &[], false);
    assert_eq!(once.code, 0);
    for line in [
        "--json commands --json",
        "commands --json --json",
        "--debug --debug --json commands",
        "--quiet --json commands --quiet",
    ] {
        let twice = dispatched(line, &[], false);
        assert_eq!(twice.code, 0, "{line}: {}", twice.stdout);
        assert_eq!(
            normalised(&twice.stdout),
            normalised(&once.stdout),
            "{line}"
        );
    }
    let plain = dispatched("--quiet commands --quiet", &[], false);
    assert_eq!(plain.code, 0);
    assert!(plain.stdout.contains("commands"), "{}", plain.stdout);
    // A flag given twice is parsed: no usage error (a preview runs).
    let strict = dispatched("--json share push --dry-run --dry-run", &[], false);
    assert_ne!(strict.code, USAGE_EXIT_CODE, "{}", strict.stdout);
    assert!(
        !strict.stdout.contains("\"code\":\"usage_"),
        "{}",
        strict.stdout
    );
    // `--repo` twice: the last one is the repository.
    let dir = std::env::temp_dir().display().to_string();
    let last = dispatched(
        &format!("--repo /nowhere-at-all --repo {dir} --json commands"),
        &[],
        false,
    );
    assert_eq!(last.code, 0, "{}", last.stdout);
    let first = dispatched(
        &format!("--repo {dir} --repo /nowhere-at-all --json commands"),
        &[],
        false,
    );
    assert_eq!(first.code, 2);
    assert!(
        first
            .stdout
            .contains("--repo /nowhere-at-all does not exist")
    );
    let root = catalog::root();
    assert_eq!(
        globals_of(
            &root,
            "--repo a --repo=b --proxy p --proxy q x",
            &Env::default()
        ),
        Globals {
            repo: Some("b".into()),
            proxy: Some("q".into()),
            ..Globals::default()
        }
    );
}

fn normalised(stdout: &str) -> String {
    regex::Regex::new(r#""duration_ms":\d+"#)
        .unwrap()
        .replace_all(stdout, "")
        .into_owned()
}

#[test]
fn framework_a_separator_before_a_command_name_is_a_usage_error() {
    // `--` ends the options: what follows is no command.
    for line in [
        "--json -- commands",
        "--json validate -- query",
        "--json generate extract -- sentinel",
    ] {
        let run = dispatched(line, &[], false);
        assert_eq!(run.code, USAGE_EXIT_CODE, "{line}: {}", run.stdout);
        assert!(run.stdout.contains("\"code\":\"usage_"), "{}", run.stdout);
    }
    let plain = dispatched("-- commands", &[], false);
    assert_eq!(plain.code, USAGE_EXIT_CODE);
    // `validate -- --json`: after `--`, `--json` is a word where
    // validate expects its command.
    let option = dispatched("--json validate -- --json", &[], false);
    assert_eq!(option.code, 2);
    assert!(
        option.stdout.contains("\"command\":\"validate\""),
        "{}",
        option.stdout
    );
    assert!(option.stdout.contains("\"code\":\"usage_unknown_command\""));
    assert!(option.stdout.contains(r#""argument":"--json""#));
}

#[test]
fn framework_a_share_option_its_subcommand_ignores_is_refused_by_its_flag() {
    for flag in ["--publish", "--no-publish"] {
        let refused = dispatched(&format!("--json share {flag} targets"), &[], false);
        assert_eq!(refused.code, USAGE_EXIT_CODE, "{}", refused.stdout);
        assert!(
            refused.stdout.contains("\"code\":\"usage_invalid_value\""),
            "{}",
            refused.stdout
        );
        let message = format!(
            "\"message\":\"{flag} configures `opentide share` itself and would be ignored \
             by `opentide share targets`.\""
        );
        assert!(refused.stdout.contains(&message), "{}", refused.stdout);
    }
    // The text modes print it in clap's layout, with the command's usage.
    let plain = dispatched(
        "share --publish status",
        &[("OPENTIDE_OUTPUT", "plain")],
        false,
    );
    assert!(
        plain.stderr.starts_with("error: --publish configures")
            && plain
                .stderr
                .contains("\nUsage: opentide share status [OPTIONS]")
            && plain.stderr.contains("For more information, try '--help'."),
        "{}",
        plain.stderr
    );
}

#[test]
fn framework_a_bare_help_group_prints_its_help_to_a_person() {
    for (line, pairs, tty) in [
        ("mcp", &[][..], false),
        ("lsp", &[("OPENTIDE_OUTPUT", "human")][..], true),
    ] {
        let bare = dispatched(line, pairs, tty);
        assert_eq!(bare.code, 2, "{line}");
        assert_eq!(bare.stderr, "", "{line}");
        assert!(
            bare.stdout.contains(&format!("opentide {line}")),
            "{line}: {}",
            bare.stdout
        );
        assert!(bare.stdout.contains("start"), "{line}");
    }
    let new = dispatched("--json new", &[], false);
    assert!(
        new.stdout
            .contains("\"error\":\"missing command: choose from threat, objective, rule\"")
    );
    let agent = dispatched("mcp", &[("AI_AGENT", "a")], false);
    assert!(agent.stdout.is_empty());
    assert!(
        agent
            .stderr
            .starts_with("error: missing command: choose from start\n")
    );
}

fn write_platform(workspace: &std::path::Path, tenant: &str) {
    let platforms = workspace.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("splunk.toml"),
        format!("[[tenants]]\nname = \"{tenant}\"\nurl = \"https://splunk.example:8089\"\n"),
    )
    .unwrap();
}

#[test]
fn framework_redaction_is_wired_to_every_source() {
    // The --proxy password, from the command line only.
    let proxy = ran(
        "--proxy http://user:pr0xy-pass@proxy.local:3128 x",
        &[],
        false,
        |_, _, _| {
            tracing::warn!(detail = "auth pr0xy-pass failed", "proxy_failed");
            Ok(0)
        },
    );
    assert!(
        proxy.stderr.contains("warning: Proxy failed"),
        "{}",
        proxy.stderr
    );
    assert!(!proxy.stderr.contains("pr0xy-pass"), "{}", proxy.stderr);
    // The tenants of OPENTIDE_REPO_ROOT's workspace.
    let workspace =
        std::env::temp_dir().join(format!("opentide-cli-repo-root-{}", std::process::id()));
    write_platform(&workspace, "tenant-acme-prod");
    let repo_root = workspace.display().to_string();
    let tenant = ran(
        "x",
        &[("OPENTIDE_REPO_ROOT", repo_root.as_str())],
        false,
        |_, _, _| {
            tracing::warn!(
                tenant = "tenant-acme-prod",
                detail = "no answer from splunk.example",
                "deploy_failed"
            );
            Ok(0)
        },
    );
    // Its hosts are hidden; a log line names the tenant (#3415).
    assert!(
        tenant.stderr.contains("no answer from ***"),
        "{}",
        tenant.stderr
    );
    assert!(
        !tenant.stderr.contains("splunk.example"),
        "{}",
        tenant.stderr
    );
    assert!(
        tenant.stderr.contains("tenant: tenant-acme-prod"),
        "{}",
        tenant.stderr
    );
    let _ = std::fs::remove_dir_all(&workspace);
}

#[test]
fn framework_log_json_is_wired_and_redacted_before_escaping() {
    let secret = "s3cr\"et\\v4lué日";
    let pairs = [("OPENTIDE_LOG_JSON", "1"), ("API_TOKEN", secret)];
    let result = ran("x", &pairs, false, |_, _, _| {
        tracing::warn!(detail = secret, "request_failed");
        tracing::warn!(detail = ?secret, "debug_field");
        tracing::warn!("{}", secret);
        Ok(0)
    });
    let lines: Vec<&str> = result.stderr.lines().collect();
    assert_eq!(lines.len(), 3, "{}", result.stderr);
    for line in &lines {
        let document = crate::json::Json::parse(line).unwrap();
        assert!(document.get("event").is_some(), "{line}");
        assert!(!line.contains("s3cr"), "{line}");
        assert!(line.contains("***"), "{line}");
    }
    // Without OPENTIDE_LOG_JSON, the readable line, redacted the same.
    let text = ran("x", &[("API_TOKEN", secret)], false, |_, _, _| {
        tracing::warn!(detail = ?secret, "debug_field");
        Ok(0)
    });
    assert_eq!(text.stderr, "warning: Debug field · detail: \"***\"\n");
}

#[test]
fn framework_a_failing_tenant_request_leaves_no_credential_in_logs_or_crash_logs() {
    // A tenant request that fails (refused), with credentials in the
    // URL's user info and query: the connector's error, logged at every
    // level and ending the run, reaches neither the output, the log nor
    // the crash log. The values are in no variable, so the run's own
    // redaction cannot be what hides them.
    let state = std::env::temp_dir().join(format!(
        "opentide-cli-tenant-failure-{}",
        std::process::id()
    ));
    let state_text = state.display().to_string();
    let pairs = [
        ("XDG_STATE_HOME", state_text.as_str()),
        ("HOME", state_text.as_str()),
        ("USERPROFILE", state_text.as_str()),
        ("LOCALAPPDATA", state_text.as_str()),
    ];
    let (secret, password) = ("q7Zk-tenant-credential-41", "pw-x9Lm3-proxy");
    // Port 1: nothing listens there, and no stand-in server of a test
    // running at the same time can take it (below every ephemeral range).
    let port = 1;
    let url = format!("http://user:{password}@127.0.0.1:{port}/api?token={secret}");
    for line in ["--debug --json x", "--debug x"] {
        let result = ran(line, &pairs, false, |_, _, _| {
            let label = opentide_connectors::TenantLabel::new("splunk", "prod");
            let client = opentide_connectors::HttpClient::new(
                &label,
                &opentide_connectors::HttpSettings::default(),
                &opentide_connectors::Environment::default(),
                None,
            )?;
            let error = opentide_connectors::runtime::block_on(async {
                let request = client
                    .request(opentide_connectors::transport::Method::GET, &url)
                    .build()?;
                let cancel = tokio_util::sync::CancellationToken::new();
                Ok::<_, opentide_connectors::transport::BuildError>(
                    client.send(request, &cancel).await,
                )
            })??
            .unwrap_err();
            tracing::error!(detail = %error, "tenant_request_failed");
            tracing::debug!(error = ?error, "tenant_request_debug");
            Err(error.into())
        });
        let mut texts = vec![
            ("stdout", result.stdout.clone()),
            ("stderr", result.stderr.clone()),
        ];
        if let Some(crate::json::Json::Str(log)) = crate::json::Json::parse(&result.stdout)
            .ok()
            .and_then(|document| document.get("failure").cloned())
            .and_then(|failure| failure.get("crash_log").cloned())
        {
            texts.push(("crash log", std::fs::read_to_string(log).unwrap()));
        }
        let all: String = texts.iter().map(|(_, text)| text.as_str()).collect();
        // The failure was reported, by its origin.
        assert!(
            all.contains(&format!("http://127.0.0.1:{port}")),
            "{line}: {all}"
        );
        for (name, text) in &texts {
            for value in [secret, password] {
                assert!(
                    !text.contains(value),
                    "{line}: {value} in the {name}:\n{text}"
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&state);
}

#[test]
fn framework_crash_log_masks_short_secret_named_variables() {
    let state =
        std::env::temp_dir().join(format!("opentide-cli-short-secret-{}", std::process::id()));
    let state_text = state.display().to_string();
    let pairs = [
        ("XDG_STATE_HOME", state_text.as_str()),
        ("HOME", state_text.as_str()),
        ("USERPROFILE", state_text.as_str()),
        ("LOCALAPPDATA", state_text.as_str()),
        // Too short to be redacted as text, but its name says secret.
        ("OPENTIDE_API_TOKEN", "abc"),
        ("OPENTIDE_LINKS", "none"),
    ];
    let crashed = ran("--json x", &pairs, false, |_, _, _| Err("boom".into()));
    let document = crate::json::Json::parse(&crashed.stdout).unwrap();
    let crate::json::Json::Str(log) = document
        .get("failure")
        .and_then(|failure| failure.get("crash_log"))
        .unwrap()
    else {
        panic!("no crash log")
    };
    let text = std::fs::read_to_string(log).unwrap();
    assert!(text.contains("  OPENTIDE_API_TOKEN=***\n"), "{text}");
    assert!(text.contains("  OPENTIDE_LINKS=none\n"), "{text}");
    let _ = std::fs::remove_dir_all(&state);
}

#[test]
fn framework_mcp_mode_never_writes_stdout_and_error_comes_first() {
    let success = ran("mcp start", &[], false, |run, out, err| {
        let outcome = Outcome {
            command: "mcp start".into(),
            status: Status::Completed,
            message: "done".into(),
            data: Object::new(),
            exit_code: ExitCode::Success,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: None,
        };
        Ok(run.emit(&outcome, &["a line".into()], out, err)?)
    });
    assert_eq!((success.code, success.stdout.as_str()), (0, ""));
    let failed = unhandled_run("--json query --platform x q");
    assert!(
        failed.stdout.starts_with("{\"error\":"),
        "{}",
        failed.stdout
    );
}

/// Human mode reports a run as an error on stderr only when it both carries a
/// failure and exits non-zero; either alone prints as a success on stdout.
#[test]
fn framework_emit_prints_an_error_only_for_a_failure_that_exits_non_zero() {
    let outcome = |status, exit_code, failure| Outcome {
        command: "x".into(),
        status,
        message: "the message".into(),
        data: Object::new(),
        exit_code,
        summary: Object::new(),
        next_actions: Vec::new(),
        failure,
    };
    let human = [("OPENTIDE_OUTPUT", "human")];
    let emitted = |outcome: Outcome| {
        ran("x", &human, false, move |run, out, err| {
            Ok(run.emit(&outcome, &["a line".into()], out, err)?)
        })
    };
    // A failure with a non-zero exit: an error on stderr, nothing on stdout.
    let failed = emitted(outcome(
        Status::Failed,
        ExitCode::Failure,
        Some(Failure::new("boom", "the message".to_owned())),
    ));
    assert_eq!(failed.code, 1);
    assert_eq!(failed.stdout, "");
    assert!(failed.stderr.contains("the message"), "{}", failed.stderr);
    // A failure recorded on a run that exits 0: a success, on stdout.
    let quiet = emitted(outcome(
        Status::Completed,
        ExitCode::Success,
        Some(Failure::new("boom", "the message".to_owned())),
    ));
    assert_eq!(quiet.code, 0);
    assert!(quiet.stdout.contains("a line"), "{}", quiet.stdout);
    assert_eq!(quiet.stderr, "");
    // A non-zero exit without a failure: the lines and outcome on stdout.
    let issues = emitted(outcome(Status::Completed, ExitCode::Failure, None));
    assert_eq!(issues.code, 1);
    assert!(issues.stdout.contains("a line"), "{}", issues.stdout);
    assert_eq!(issues.stderr, "");
}

#[test]
fn framework_colour_follows_term_and_the_forcing_variables() {
    // TERM=DUMB in any case: no SGR, even in human mode on a terminal.
    let dumb = dispatched(
        "deploy",
        &[("OPENTIDE_OUTPUT", "human"), ("TERM", "DUMB")],
        true,
    );
    assert!(!dumb.stderr.contains('\u{1b}'), "{}", dumb.stderr);
    let coloured = dispatched(
        "deploy",
        &[("OPENTIDE_OUTPUT", "human"), ("TERM", "xterm")],
        true,
    );
    assert!(coloured.stderr.contains('\u{1b}'), "{}", coloured.stderr);
    // FORCE_COLOR and CLICOLOR_FORCE colour a pipe, under CI and under
    // TERM=dumb; NO_COLOR and FORCE_COLOR=0 win or switch it off; a
    // machine mode never takes colour.
    let sgr = |pairs: &[(&str, &str)], tty: bool| {
        let ran = dispatched("deploy", pairs, tty);
        assert_ne!(ran.stderr, "", "{pairs:?}");
        ran.stderr.contains('\u{1b}')
    };
    assert!(!sgr(&[], false));
    assert!(sgr(&[("FORCE_COLOR", "1")], false));
    assert!(sgr(&[("CLICOLOR_FORCE", "1")], false));
    assert!(sgr(&[("FORCE_COLOR", "1"), ("CI", "true")], false));
    assert!(sgr(&[("FORCE_COLOR", "1"), ("TERM", "dumb")], true));
    assert!(!sgr(&[("FORCE_COLOR", "0")], false));
    assert!(!sgr(&[("CLICOLOR_FORCE", "0")], false));
    assert!(!sgr(&[("FORCE_COLOR", "1"), ("NO_COLOR", "1")], false));
    assert!(!sgr(
        &[("FORCE_COLOR", "0"), ("CLICOLOR_FORCE", "1")],
        false
    ));
    assert!(!sgr(
        &[("FORCE_COLOR", "1"), ("OPENTIDE_OUTPUT", "agent")],
        false
    ));
    // Blank and unusual values; machine modes (--json, a detected coding
    // agent) and usage errors never take forced colour.
    assert!(!sgr(&[("FORCE_COLOR", "1"), ("NO_COLOR", " ")], false));
    assert!(!sgr(&[("FORCE_COLOR", "no")], false));
    assert!(!sgr(&[("FORCE_COLOR", "off")], false));
    assert!(!sgr(&[("FORCE_COLOR", " ")], false));
    assert!(sgr(&[("FORCE_COLOR", "1"), ("CLICOLOR_FORCE", "0")], false));
    assert!(!sgr(&[("FORCE_COLOR", "1"), ("CLAUDECODE", "1")], false));
    let json = dispatched("--json deploy", &[("FORCE_COLOR", "1")], false);
    assert!(
        !json.stdout.contains('\u{1b}') && !json.stderr.contains('\u{1b}'),
        "{}{}",
        json.stdout,
        json.stderr
    );
    let usage = dispatched("--json nonesuch", &[("FORCE_COLOR", "1")], false);
    assert_eq!(usage.code, 2);
    assert!(!usage.stdout.contains('\u{1b}'), "{}", usage.stdout);
}

#[test]
fn framework_an_explicit_human_output_or_no_color_flag_decides_colour() {
    // OPENTIDE_OUTPUT=human is explicit: it keeps colour at a terminal
    // even with --no-color (documented in global-options.md).
    let human = dispatched("deploy --no-color", &[("OPENTIDE_OUTPUT", "human")], true);
    assert!(human.stderr.contains('\u{1b}'), "{}", human.stderr);
    let human = dispatched(
        "deploy",
        &[("OPENTIDE_OUTPUT", "human"), ("NO_COLOR", "1")],
        true,
    );
    assert!(human.stderr.contains('\u{1b}'), "{}", human.stderr);
    // An explicit --no-color wins over FORCE_COLOR and CLICOLOR_FORCE, as
    // NO_COLOR does, on a pipe and at a terminal.
    let flagged = |pairs: &[(&str, &str)], tty: bool| {
        let ran = dispatched("deploy --no-color", pairs, tty);
        assert_ne!(ran.stderr, "", "{pairs:?}");
        ran.stderr.contains('\u{1b}')
    };
    assert!(!flagged(&[("FORCE_COLOR", "1")], false));
    assert!(!flagged(&[("CLICOLOR_FORCE", "1")], false));
    assert!(!flagged(&[("FORCE_COLOR", "1"), ("TERM", "dumb")], true));
}

#[test]
fn framework_help_is_coloured_where_colour_is_forced_and_only_there() {
    // --help is coloured where colour is forced, and only there.
    let helped = |line: &str, pairs: &[(&str, &str)]| {
        let ran = dispatched(line, pairs, false);
        assert_eq!(ran.code, 0, "{line} {pairs:?}");
        ran.stdout.contains('\u{1b}')
    };
    assert!(!helped("--help", &[]));
    assert!(helped("--help", &[("FORCE_COLOR", "1")]));
    assert!(helped("validate --help", &[("CLICOLOR_FORCE", "1")]));
    assert!(!helped("--help", &[("FORCE_COLOR", "0")]));
    assert!(!helped(
        "--help",
        &[("FORCE_COLOR", "1"), ("NO_COLOR", "1")]
    ));
    assert!(!helped("--no-color --help", &[("FORCE_COLOR", "1")]));
    assert!(!helped(
        "--help",
        &[("FORCE_COLOR", "1"), ("OPENTIDE_OUTPUT", "agent")]
    ));
}

#[test]
fn framework_a_bare_argv_a_short_help_and_a_valued_flag_are_usage_errors() {
    // A bare argv in machine mode is the usage error, not help.
    let bare = dispatched("--json", &[], false);
    assert_eq!(bare.code, 2);
    assert!(
        bare.stdout
            .contains("requires a subcommand but one was not provided"),
        "{}",
        bare.stdout
    );
    // `-h` is no option (#841): `--help` is the one help option.
    let short = dispatched("--json -h", &[], false);
    assert_eq!(short.code, 2, "{}", short.stdout);
    assert!(
        short.stdout.contains("\"code\":\"usage_unknown_option\""),
        "{}",
        short.stdout
    );
    // A flag given a value: clap's usage error.
    let valued = dispatched("--json=1 explain x", &[], false);
    assert_eq!(valued.code, 2);
    assert!(
        valued
            .stderr
            .starts_with("error: unexpected value '1' for '--json' found"),
        "{}",
        valued.stderr
    );
    let missing = dispatched("--json info --platform", &[], false);
    assert!(
        missing
            .stdout
            .contains("\"command\":\"info\",\"duration_ms\""),
        "{}",
        missing.stdout
    );
}

/// `--show-completion` and `--install-completion` (#841, D2): clap's
/// script for the shell named after the option, or the shell the run is
/// in; a word that is no shell is a usage error naming the form.
#[test]
fn completion_scripts_are_shown_and_installed() {
    let shown = dispatched("--show-completion zsh", &[], false);
    assert_eq!(shown.code, 0, "{}", shown.stderr);
    assert!(
        shown.stdout.starts_with("#compdef opentide"),
        "{}",
        shown.stdout
    );
    let detected = dispatched("--show-completion", &[("SHELL", "/usr/bin/fish")], false);
    assert_eq!(detected.code, 0, "{}", detected.stderr);
    let bad = dispatched("--json --show-completion bash zsh", &[], false);
    assert_eq!(bad.code, 2);
    assert!(
        bad.stdout.contains(
            "--show-completion: \\\"bash zsh\\\" is not a supported shell. \
             Use: opentide --show-completion [bash|zsh|fish|powershell|pwsh]"
        ),
        "{}",
        bad.stdout
    );
    assert!(bad.stdout.contains("\"code\":\"usage_invalid_value\""));
    // At a terminal: clap's layout, the root's usage and the help hint.
    let plain = dispatched(
        "--show-completion bash zsh",
        &[("OPENTIDE_OUTPUT", "plain")],
        false,
    );
    assert_eq!(plain.code, 2);
    assert!(
        plain
            .stderr
            .starts_with("error: --show-completion: \"bash zsh\"")
            && plain
                .stderr
                .contains("\nUsage: opentide [OPTIONS] <COMMAND>")
            && plain.stderr.contains("For more information, try '--help'."),
        "{}",
        plain.stderr
    );
    let home = tempfile::tempdir().unwrap();
    let home_text = home.path().display().to_string();
    // The home folder is USERPROFILE on Windows, HOME elsewhere.
    let home_variable = if cfg!(windows) { "USERPROFILE" } else { "HOME" };
    let installed = dispatched(
        "--json --install-completion bash",
        &[(home_variable, home_text.as_str())],
        false,
    );
    assert_eq!(installed.code, 0, "{}", installed.stdout);
    assert!(
        installed
            .stdout
            .starts_with("{\"shell\":\"bash\",\"path\":"),
        "{}",
        installed.stdout
    );
    assert!(
        installed
            .stdout
            .contains("{\"command\":\"source ~/.bashrc\",\"reason\":\"or restart your shell\"}"),
        "{}",
        installed.stdout
    );
    // The script asks opentide for each Tab press's candidates.
    let installed_script =
        std::fs::read_to_string(home.path().join(".bash_completions/opentide.sh")).unwrap();
    assert!(
        installed_script.contains("_OPENTIDE_COMPLETE=\"bash\""),
        "{installed_script}"
    );
    let homeless = dispatched("--install-completion fish", &[(home_variable, "")], false);
    assert_eq!(homeless.code, 1, "{}", homeless.stderr);
    assert!(
        homeless
            .stderr
            .contains("Could not install fish completion"),
        "{}",
        homeless.stderr
    );
}

/// A bare `opentide` at a terminal is the home screen (D3); with no
/// terminal, the help.
#[test]
fn a_bare_run_at_a_terminal_is_the_home_screen() {
    let home = dispatched("", &[("OPENTIDE_OUTPUT", "human")], true);
    assert_eq!(home.code, 0);
    assert!(home.stdout.contains("Suggested next"), "{}", home.stdout);
    let help = dispatched("", &[], false);
    assert_eq!(help.code, 0);
    assert!(help.stdout.contains("Usage: opentide"), "{}", help.stdout);
}

/// `--verbose` is a global flag, accepted after the command like
/// `--quiet`; with `--quiet` it is a usage error (opentide 0.28.1).
#[test]
fn verbose_is_a_root_flag_that_quiet_refuses() {
    let root = catalog::root();
    assert!(globals_of(&root, "--verbose lint", &Env::default()).verbose);
    assert!(!globals_of(&root, "lint", &Env::default()).verbose);
    assert!(globals_of(&root, "lint --verbose", &Env::default()).verbose);
    for line in [
        "--quiet --verbose --json commands",
        "--json commands --verbose --quiet",
    ] {
        let both = dispatched(line, &[], false);
        assert_eq!(both.code, USAGE_EXIT_CODE, "{line}: {}", both.stdout);
        assert!(
            both.stdout
                .contains("--quiet and --verbose cannot be used together"),
            "{}",
            both.stdout
        );
        assert!(
            both.stdout.contains("\"code\":\"usage_error\""),
            "{}",
            both.stdout
        );
        assert!(
            both.stdout.contains("\"argument\":\"--verbose\""),
            "{}",
            both.stdout
        );
    }
    let verbose = dispatched("--verbose --json commands", &[], false);
    assert_eq!(verbose.code, 0, "{}", verbose.stdout);
}

fn globals_of(root: &clap::Command, text: &str, env: &Env) -> Globals {
    let args: Vec<String> = text.split_whitespace().map(str::to_owned).collect();
    globals(&args, &lenient_matches(root, &args), env)
}

/// `generate <phase>...`: the words after `generate` that are no
/// subcommand are its phases. An unknown phase is a usage error; with no
/// phase it is the full pipeline; the subcommands still run as
/// subcommands.
#[test]
fn generate_takes_its_phases_as_words() {
    let unknown = dispatched("--json generate schemas explrer", &[], false);
    assert_eq!(unknown.code, 2, "{}", unknown.stdout);
    assert!(
        unknown.stdout.contains(
            "Unknown generation phase explrer. Pass one or more of: schemas, snippets, templates, vocabs."
        ),
        "{}",
        unknown.stdout
    );
    assert!(unknown.stdout.contains("\"code\":\"usage_invalid_choice\""));
    assert!(unknown.stdout.contains("\"argument\":\"phase\""));
    // The full pipeline runs here (UC-6.0): its six phases, in a fresh
    // workspace of its own (outside one, generate writes nothing).
    let folder = tempfile::tempdir().unwrap();
    std::fs::create_dir(folder.path().join(".opentide")).unwrap();
    let line = format!("--json --repo {} generate", folder.path().display());
    let pipeline = dispatched(&line, &[], false);
    assert_eq!(pipeline.code, 0, "{}", pipeline.stdout);
    assert!(
        pipeline.stdout.starts_with(
            "{\"phases\":[\"docs\",\"exports\",\"vocabs\",\"templates\",\"schemas\",\"snippets\"],"
        ),
        "{}",
        pipeline.stdout
    );
    assert!(
        pipeline.stdout.contains("· 6 phases"),
        "{}",
        pipeline.stdout
    );
    // The phases end at the first `-` word: what follows is
    // `generate`'s own options.
    for (argv, option) in [
        ("--json generate schemas --bogus", "--bogus"),
        ("--json generate schemas templates --repo .", "--repo"),
    ] {
        let flag = dispatched(argv, &[], false);
        assert_eq!(flag.code, 2, "{}", flag.stdout);
        assert!(
            flag.stdout.contains("\"code\":\"usage_unknown_option\""),
            "{}",
            flag.stdout
        );
        assert!(flag.stdout.contains(option), "{}", flag.stdout);
        assert!(!flag.stdout.contains("generation phase"), "{}", flag.stdout);
    }
    let help = dispatched("generate schemas --help", &[], false);
    assert_eq!(help.code, 0, "{}", help.stdout);
    assert!(
        help.stdout.contains("Usage: opentide generate"),
        "{}",
        help.stdout
    );
    // A phase word before a subcommand name is still an unknown phase.
    for argv in [
        "generate schemas extract elastic",
        "generate schemas inflight",
        "generate schemas help",
    ] {
        for json in ["", "--json "] {
            let line = format!("{json}{argv}");
            let refused = dispatched(&line, &[], false);
            let shown = format!("{}{}", refused.stdout, refused.stderr);
            assert_eq!(refused.code, 2, "{line}: {shown}");
            assert!(
                shown.contains("Unknown generation phase"),
                "{line}: {shown}"
            );
            if !json.is_empty() {
                assert!(
                    refused.stdout.contains("\"code\":\"usage_invalid_choice\"")
                        && refused.stdout.contains("\"argument\":\"phase\""),
                    "{line}: {}",
                    refused.stdout
                );
            }
        }
    }
    let subcommand = dispatched("--json generate inflight prune --bogus", &[], false);
    assert!(
        subcommand.stdout.contains("usage_unknown_option"),
        "{}",
        subcommand.stdout
    );
}

#[test]
fn a_repo_root_variable_naming_no_folder_is_a_usage_error() {
    // `--json` prints a message as a JSON string, where a Windows path's
    // `\` is escaped: the test reads the fields rather than the bytes.
    fn failure_message(stdout: &str) -> String {
        let value: serde_json::Value =
            serde_json::from_str(stdout).unwrap_or_else(|err| panic!("{err}: {stdout}"));
        value["failure"]["message"]
            .as_str()
            .unwrap_or_default()
            .to_owned()
    }
    // A10 (smoke test): `OPENTIDE_REPO_ROOT=/nonexist opentide validate`
    // passed on an empty catalogue, where `--repo /nonexist` exits 2.
    let missing =
        std::env::temp_dir().join(format!("opentide-cli-no-such-root-{}", std::process::id()));
    let shown = missing.to_string_lossy().into_owned();
    let pairs = [("OPENTIDE_REPO_ROOT", shown.as_str())];
    for line in ["validate", "info", "--json validate"] {
        let ran = dispatched(line, &pairs, false);
        assert_eq!(
            ran.code, USAGE_EXIT_CODE,
            "{line}: {}{}",
            ran.stdout, ran.stderr
        );
        let said = format!("{}{}", ran.stdout, ran.stderr);
        let message = format!("OPENTIDE_REPO_ROOT={shown} does not exist");
        let printed = if line.starts_with("--json") {
            failure_message(&ran.stdout)
        } else {
            said.clone()
        };
        assert!(printed.contains(&message), "{line}: {said}");
    }
    let json = dispatched("--json validate", &pairs, false);
    assert!(json.stdout.contains("\"code\":\"usage_invalid_value\""));
    assert!(json.stdout.contains("\"argument\":\"OPENTIDE_REPO_ROOT\""));
    // `--repo` wins over the variable; an empty value names no folder.
    let here = std::env::temp_dir();
    let line = format!("--repo {} --json commands", here.display());
    assert_eq!(dispatched(&line, &pairs, false).code, 0);
    assert_eq!(
        dispatched("--json commands", &[("OPENTIDE_REPO_ROOT", "")], false).code,
        0
    );
    // OPENTIDE_TIDE_WORKSPACE is held to the same test, as the MCP
    // server holds it: a real repository root with a typo in the Tide
    // workspace checked an empty catalogue.
    let root = tempfile::tempdir().unwrap();
    let shown_root = root.path().to_string_lossy().into_owned();
    let split = [
        ("OPENTIDE_REPO_ROOT", shown_root.as_str()),
        ("OPENTIDE_TIDE_WORKSPACE", shown.as_str()),
    ];
    let ran = dispatched("--json validate", &split, false);
    assert_eq!(ran.code, USAGE_EXIT_CODE, "{}", ran.stdout);
    assert!(
        failure_message(&ran.stdout)
            .contains(&format!("OPENTIDE_TIDE_WORKSPACE={shown} does not exist")),
        "{}",
        ran.stdout
    );
    assert!(
        ran.stdout
            .contains("\"argument\":\"OPENTIDE_TIDE_WORKSPACE\"")
    );
    // `doctor` runs anyway and fails its workspace check on it.
    let doctor = dispatched("--json doctor --offline", &split, false);
    assert_ne!(doctor.code, USAGE_EXIT_CODE, "{}", doctor.stdout);
    assert!(
        doctor.stdout.contains("does not exist")
            && doctor.stdout.contains("OPENTIDE_TIDE_WORKSPACE="),
        "{}{}",
        doctor.stdout,
        doctor.stderr
    );
    // A Tide workspace that is a folder passes the test.
    let detections = root.path().join("detections");
    std::fs::create_dir_all(detections.join(".opentide")).unwrap();
    let shown_detections = detections.to_string_lossy().into_owned();
    let fine = [
        ("OPENTIDE_REPO_ROOT", shown_root.as_str()),
        ("OPENTIDE_TIDE_WORKSPACE", shown_detections.as_str()),
    ];
    assert_ne!(
        dispatched("--json validate", &fine, false).code,
        USAGE_EXIT_CODE
    );
    // `doctor` reports it as its failed workspace check instead.
    let doctor = dispatched("--json doctor --offline", &pairs, false);
    assert_ne!(doctor.code, USAGE_EXIT_CODE, "{}", doctor.stdout);
    let value: serde_json::Value = serde_json::from_str(&doctor.stdout)
        .unwrap_or_else(|err| panic!("{err}: {}", doctor.stdout));
    let workspace = value["checks"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|check| check["code"] == "workspace")
        .and_then(|check| check["message"].as_str())
        .unwrap_or_default();
    assert!(
        workspace.contains(&format!("Workspace {shown} does not exist")),
        "{}{}",
        doctor.stdout,
        doctor.stderr
    );
}

#[test]
fn a_data_root_naming_no_folder_is_a_usage_error() {
    // A9 (smoke test): `--data /definitely/missing validate` passed, and
    // so did `OPENTIDE_DATA_ROOT=/nonexist`. The data root changes only
    // `--technique` completion, so a path that names no folder was
    // accepted and ignored: held to the same test as `--repo`.
    fn failure(stdout: &str) -> (String, String, String) {
        let value: serde_json::Value =
            serde_json::from_str(stdout).unwrap_or_else(|err| panic!("{err}: {stdout}"));
        let text = |key: &str| {
            value["failure"][key]
                .as_str()
                .unwrap_or_default()
                .to_owned()
        };
        (text("code"), text("message"), text("argument"))
    }
    let scratch = tempfile::tempdir().unwrap();
    let missing = scratch
        .path()
        .join("missing")
        .to_string_lossy()
        .into_owned();
    let file = scratch.path().join("data.txt");
    std::fs::write(&file, "x").unwrap();
    let file = file.to_string_lossy().into_owned();
    let here = scratch.path().to_string_lossy().into_owned();
    for command in ["validate", "info", "mcp start", "serve"] {
        let line = format!("--json --data {missing} {command}");
        let ran = dispatched(&line, &[], false);
        assert_eq!(
            ran.code, USAGE_EXIT_CODE,
            "{line}: {}{}",
            ran.stdout, ran.stderr
        );
        // The servers' protocol is stdout's: their usage error is text on
        // stderr.
        if ran.stdout.is_empty() {
            assert!(
                ran.stderr
                    .contains(&format!("error: --data {missing} does not exist")),
                "{line}: {}",
                ran.stderr
            );
            continue;
        }
        let (code, message, argument) = failure(&ran.stdout);
        assert_eq!(code, "usage_invalid_value", "{line}");
        assert_eq!(
            message,
            format!("--data {missing} does not exist"),
            "{line}"
        );
        assert_eq!(argument, "--data", "{line}");
    }
    // The variable is held to the same test, and says it is the variable.
    for (value, problem) in [(&missing, "does not exist"), (&file, "is not a directory")] {
        let ran = dispatched("--json validate", &[("OPENTIDE_DATA_ROOT", value)], false);
        assert_eq!(ran.code, USAGE_EXIT_CODE, "{}{}", ran.stdout, ran.stderr);
        let (code, message, argument) = failure(&ran.stdout);
        assert_eq!(code, "usage_invalid_value");
        assert_eq!(message, format!("OPENTIDE_DATA_ROOT={value} {problem}"));
        assert_eq!(argument, "OPENTIDE_DATA_ROOT");
    }
    // A typed `--data` replaces the variable; an empty variable names no
    // folder; a folder passes.
    let with_folder = format!("--data {here} --json commands");
    assert_eq!(
        dispatched(&with_folder, &[("OPENTIDE_DATA_ROOT", &missing)], false).code,
        0
    );
    assert_eq!(
        dispatched("--json commands", &[("OPENTIDE_DATA_ROOT", "")], false).code,
        0
    );
    assert_eq!(
        dispatched("--json commands", &[("OPENTIDE_DATA_ROOT", &here)], false).code,
        0
    );
    // The text modes print it as the other usage errors of the root.
    let plain = dispatched("validate", &[("OPENTIDE_DATA_ROOT", &missing)], false);
    assert_eq!(plain.code, USAGE_EXIT_CODE);
    assert!(
        plain
            .stderr
            .contains(&format!("OPENTIDE_DATA_ROOT={missing} does not exist")),
        "{}{}",
        plain.stdout,
        plain.stderr
    );
}

#[test]
fn a_configuration_file_that_does_not_parse_is_framed_in_the_text_modes() {
    // B10 (smoke test): the failure was one `path:line:column: problem`
    // line, where every finding of `validate` has a code frame. The
    // source line and the place are drawn above the `✗` line, by every
    // command that opens the workspace.
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::create_dir_all(dir.path().join("objects")).unwrap();
    std::fs::write(
        platforms.join("sentinel.toml"),
        "enabled = true\n[platform\n",
    )
    .unwrap();
    let repo = dir.path().display().to_string();
    for command in [
        "validate",
        "lint",
        "info",
        "deploy --dry-run --all",
        "generate docs",
    ] {
        let line = format!("--repo {repo} {command}");
        let ran = dispatched(&line, &[], false);
        assert_eq!(ran.code, 1, "{command}: {}{}", ran.stdout, ran.stderr);
        let frame = [
            "error[config_parse]: Could not parse configuration TOML: unclosed table, expected `]`",
            "╭─▶ .opentide/configurations/platforms/sentinel.toml:2:10",
            "2 │ [platform",
            "help: fix the TOML syntax at this position, then run the command again",
        ];
        for part in frame {
            assert!(
                ran.stderr.contains(part),
                "{command}: {part}\n{}",
                ran.stderr
            );
        }
        // The frame comes first; the `✗` line still names the place.
        let frame_at = ran.stderr.find("error[config_parse]").unwrap();
        assert!(
            Some(frame_at) < ran.stderr.rfind("✗"),
            "{command}: {}",
            ran.stderr
        );
        assert!(
            ran.stderr
                .contains("sentinel.toml:2:10: unclosed table, expected `]`"),
            "{command}: {}",
            ran.stderr
        );
        // `--json` stays one document, without frames.
        let json = dispatched(&format!("{line} --json"), &[], false);
        assert_eq!(json.code, 1, "{command}");
        assert!(
            !json.stderr.contains("error[config_parse]"),
            "{}",
            json.stderr
        );
    }
}

#[test]
fn deploy_reports_a_rule_file_that_is_not_one_mapping_as_yaml_parse() {
    // D9 (smoke test): a broken rule file stopped `deploy` with
    // `command_failed`, an absolute path and no diagnostics, where
    // `docs/cli/json-output.md` documents `yaml_parse` with the file and
    // line.
    let dir = tempfile::tempdir().unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::create_dir_all(dir.path().join(".opentide/configurations/platforms")).unwrap();
    std::fs::write(
        dir.path()
            .join(".opentide/configurations/platforms/sentinel.toml"),
        "[platform]\nenabled = true\n",
    )
    .unwrap();
    let repo = dir.path().display().to_string();
    for (name, text, place, said) in [
        (
            "broken.yaml",
            "name: [\n",
            "objects/rules/broken.yaml:2:1",
            "while parsing a node, did not find expected node content",
        ),
        (
            "list.yaml",
            "- a\n- b\n",
            "objects/rules/list.yaml:1:1",
            "expected a mapping at the top of the file, found a list",
        ),
    ] {
        std::fs::write(rules.join(name), text).unwrap();
        for command in [
            "deploy --dry-run --all --strategy PREVIEW --platform sentinel",
            "deploy --all --strategy PREVIEW --platform sentinel",
        ] {
            let line = format!("--repo {repo} --json {command}");
            let ran = dispatched(&line, &[], false);
            assert_eq!(ran.code, 1, "{command}: {}{}", ran.stdout, ran.stderr);
            let document: serde_json::Value = serde_json::from_str(&ran.stdout)
                .unwrap_or_else(|err| panic!("{command}: {err}: {}", ran.stdout));
            assert_eq!(document["failure"]["code"], "yaml_parse", "{command}");
            let message = document["failure"]["message"].as_str().unwrap_or_default();
            assert!(
                message.starts_with(&format!("{place}: ")) && message.contains(said),
                "{command}: {message}"
            );
            let found = &document["diagnostics"][0];
            assert_eq!(found["code"], "yaml_parse", "{command}: {document}");
            assert_eq!(found["path"], format!("objects/rules/{name}"), "{command}");
            assert!(found["line"].as_u64().is_some(), "{command}: {found}");
            assert!(found["column"].as_u64().is_some(), "{command}: {found}");
            // The text modes frame it above the `✗` line.
            let human = dispatched(&format!("--repo {repo} {command}"), &[], false);
            assert_eq!(human.code, 1, "{command}");
            for part in [
                "error[yaml_parse]: Could not parse object YAML",
                &format!("╭─▶ {place}"),
            ] {
                assert!(
                    human.stderr.contains(part),
                    "{command}: {part}\n{}",
                    human.stderr
                );
            }
            assert!(
                human.stderr.contains(&format!("{place}: ")),
                "{command}: {}",
                human.stderr
            );
        }
        std::fs::remove_file(rules.join(name)).unwrap();
    }
}

#[test]
fn validate_query_live_reports_a_rule_file_that_is_not_one_mapping_as_yaml_parse() {
    // Part of #1659: `deploy` reported such a file as `yaml_parse` with its
    // place (D9), and `validate query --live` still stopped with
    // `command_failed`, an absolute path and no diagnostics.
    let dir = tempfile::tempdir().unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::create_dir_all(dir.path().join(".opentide/configurations/platforms")).unwrap();
    std::fs::write(
        dir.path()
            .join(".opentide/configurations/platforms/sentinel.toml"),
        "[platform]\nenabled = true\n",
    )
    .unwrap();
    let repo = dir.path().display().to_string();
    for (name, text, place, said) in [
        (
            "broken.yaml",
            "name: [\n",
            "objects/rules/broken.yaml:2:1",
            "while parsing a node, did not find expected node content",
        ),
        (
            "list.yaml",
            "- a\n- b\n",
            "objects/rules/list.yaml:1:1",
            "expected a mapping at the top of the file, found a list",
        ),
    ] {
        std::fs::write(rules.join(name), text).unwrap();
        let command = "validate query --live --platform sentinel";
        let line = format!("--repo {repo} --json {command}");
        let ran = dispatched(&line, &[], false);
        assert_eq!(ran.code, 1, "{name}: {}{}", ran.stdout, ran.stderr);
        let document: serde_json::Value = serde_json::from_str(&ran.stdout)
            .unwrap_or_else(|err| panic!("{name}: {err}: {}", ran.stdout));
        assert_eq!(
            document["failure"]["code"], "yaml_parse",
            "{name}: {document}"
        );
        let message = document["failure"]["message"].as_str().unwrap_or_default();
        assert!(
            message.starts_with(&format!("{place}: ")) && message.contains(said),
            "{name}: {message}"
        );
        let found = &document["diagnostics"][0];
        assert_eq!(found["code"], "yaml_parse", "{name}: {document}");
        assert_eq!(found["path"], format!("objects/rules/{name}"), "{name}");
        assert!(found["line"].as_u64().is_some(), "{name}: {found}");
        assert!(found["column"].as_u64().is_some(), "{name}: {found}");
        // The text modes frame it above the `✗` line.
        let human = dispatched(&format!("--repo {repo} {command}"), &[], false);
        assert_eq!(human.code, 1, "{name}");
        for part in [
            "error[yaml_parse]: Could not parse object YAML",
            &format!("╭─▶ {place}"),
        ] {
            assert!(
                human.stderr.contains(part),
                "{name}: {part}\n{}",
                human.stderr
            );
        }
        assert!(
            human.stderr.contains(&format!("{place}: ")),
            "{name}: {}",
            human.stderr
        );
        std::fs::remove_file(rules.join(name)).unwrap();
    }
}

#[test]
fn an_agent_at_a_terminal_keeps_each_line_whole() {
    // Review of #1691: an agent's pty is a terminal, and its output
    // must not wrap there either.
    let scratch = tempfile::tempdir().unwrap();
    let path = scratch.path().join("w");
    let line = format!(
        "setup --yes --path {} --name X --platform sentinel --platform microsoft_defender",
        path.display()
    );
    let ran = dispatched_at(&line, &[("OPENTIDE_OUTPUT", "agent")], 60);
    assert_eq!(ran.code, 0, "{}{}", ran.stdout, ran.stderr);
    let row = ran
        .stdout
        .lines()
        .find(|row| row.contains("platforms/microsoft_defender.toml"))
        .unwrap_or_else(|| panic!("{}", ran.stdout));
    assert!(
        row.trim_end().ends_with("platform configuration"),
        "{row:?}"
    );
    assert!(
        ran.stdout
            .lines()
            .any(|row| row.contains("objects/") && row.contains("your detection catalogue")),
        "{}",
        ran.stdout
    );
    // A person's terminal of 60 columns wraps the same rows.
    std::fs::remove_dir_all(&path).unwrap();
    let ran = dispatched_at(&line, &[("OPENTIDE_OUTPUT", "human")], 60);
    assert!(
        !ran.stdout
            .lines()
            .any(|row| row.contains("objects/") && row.contains("your detection catalogue")),
        "{}",
        ran.stdout
    );
}

/// #4649: each command failed with `command_failed`.
#[test]
fn a_retired_configuration_file_is_its_own_code_on_every_command() {
    for retired in ["global.toml", "schema.toml", "systems/splunk.toml"] {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join(".opentide/configurations").join(retired);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, "x = 1\n").unwrap();
        let repo = dir.path().display().to_string();
        for command in [
            "validate",
            "lint",
            "validate query",
            "validate query --live --platform sentinel",
            "info",
            "new rule --name Probe --platform sentinel",
            "share status",
            "deploy --dry-run --all",
            "deploy --all",
            "generate",
            "generate docs",
            "query --platform sentinel StormEvents",
            "generate extract sentinel",
            "generate inflight prune",
            "deploy retire-staging --forge github",
            "deploy change-states --forge github --output states.json",
            "sync sysdig",
            "sync splunk",
        ] {
            let ran = dispatched(&format!("--repo {repo} --json {command}"), &[], false);
            let said = format!("{retired}, {command}: {}{}", ran.stdout, ran.stderr);
            assert_eq!(ran.code, 1, "{said}");
            assert!(
                ran.stdout
                    .contains("\"failure\":{\"code\":\"retired_configuration_file\""),
                "{said}"
            );
            assert!(ran.stdout.contains("is not read by opentide"), "{said}");
        }
    }
}

#[test]
fn a_configuration_file_that_does_not_parse_is_config_parse_on_every_command() {
    // D9, B10 (smoke test): `[platform` in a platform TOML failed each
    // command with `command_failed`, an absolute path and no position.
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::create_dir_all(dir.path().join("objects")).unwrap();
    std::fs::write(
        platforms.join("sentinel.toml"),
        "enabled = true\n[platform\n",
    )
    .unwrap();
    let repo = dir.path().display().to_string();
    for command in [
        "validate",
        "lint",
        "validate query",
        "validate query --live --platform sentinel",
        "info",
        "new rule --name Probe --platform sentinel",
        "share status",
        "deploy --dry-run --all",
        "deploy --all",
        "generate docs",
        // #1659: each read the configuration and took its error for
        // absence, or for a failure of its own.
        "query --platform sentinel StormEvents",
        "query --platform sentinel --rule 11111111-1111-4111-8111-111111111111",
        "generate extract defender",
        "generate extract elastic",
        "generate extract sentinel",
        "generate inflight prune",
        "deploy retire-staging --forge github",
        "deploy change-states --forge github --output states.json",
        "setup vscode",
        // #4634: each said that the platform has no tenants configured.
        "sync sysdig",
        "sync sysdig --check",
        "sync splunk",
        "sync splunk --check",
    ] {
        let line = format!("--repo {repo} --json {command}");
        let ran = dispatched(&line, &[], false);
        assert_eq!(ran.code, 1, "{command}: {}{}", ran.stdout, ran.stderr);
        assert!(
            ran.stdout.contains("\"code\":\"config_parse\""),
            "{command}: {}",
            ran.stdout
        );
        assert!(
            ran.stdout
                .contains(".opentide/configurations/platforms/sentinel.toml:2:"),
            "{command}: {}",
            ran.stdout
        );
    }
    // `lint.toml` exits 2 for every problem it has, its syntax too.
    std::fs::write(
        dir.path().join(".opentide/configurations/lint.toml"),
        "[metadata]\nrequired = [\n",
    )
    .unwrap();
    let ran = dispatched(&format!("--repo {repo} --json lint"), &[], false);
    assert_eq!(ran.code, 2, "{}{}", ran.stdout, ran.stderr);
    assert!(
        ran.stdout.contains("\"code\":\"lint_invalid_value\"")
            && ran.stdout.contains("configurations/lint.toml:2:"),
        "{}",
        ran.stdout
    );
    std::fs::remove_file(dir.path().join(".opentide/configurations/lint.toml")).unwrap();
    // A file that cannot be read (here: not UTF-8; permissions take the
    // same path) has no syntax to fix: its own message and help.
    std::fs::write(platforms.join("sentinel.toml"), b"enabled = \xff\n").unwrap();
    let ran = dispatched(&format!("--repo {repo} --json validate"), &[], false);
    assert_eq!(ran.code, 1, "{}", ran.stdout);
    assert!(
        ran.stdout.contains("sentinel.toml: cannot be read: "),
        "{}",
        ran.stdout
    );
    assert!(
        ran.stdout.contains("Could not read the configuration file"),
        "{}",
        ran.stdout
    );
    assert!(
        !ran.stdout.contains("fix the TOML syntax"),
        "{}",
        ran.stdout
    );
}

#[test]
fn plain_output_keeps_each_line_whole() {
    // A13/B11 (smoke test): a redirected `setup` broke its summary rows
    // at 80 columns, the purpose on a line of its own.
    let scratch = tempfile::tempdir().unwrap();
    let path = scratch.path().join("w");
    let line = format!(
        "setup --yes --path {} --name X --platform sentinel --platform microsoft_defender",
        path.display()
    );
    for (pairs, mode) in [
        (&[][..], "plain"),
        (&[("OPENTIDE_OUTPUT", "agent")][..], "agent"),
        // Human output redirected to a file is not wrapped either.
        (&[("OPENTIDE_OUTPUT", "human")][..], "human"),
    ] {
        let _ = std::fs::remove_dir_all(&path);
        let ran = dispatched(&line, pairs, false);
        assert_eq!(ran.code, 0, "{mode}: {}{}", ran.stdout, ran.stderr);
        let row = ran
            .stdout
            .lines()
            .find(|row| row.contains("platforms/microsoft_defender.toml"))
            .unwrap_or_else(|| panic!("{mode}: {}", ran.stdout));
        assert!(row.len() > 80, "{mode}: {row:?}");
        assert!(
            row.trim_end().ends_with("platform configuration"),
            "{mode}: {row:?}"
        );
    }
}

/// #2996: clap's usage error echoes what was typed. A mistyped command that
/// holds the value of a credential variable (here `OPENTIDE_API_TOKEN`) must
/// not print it, in the text modes or under `--json`.
#[test]
fn a_usage_error_does_not_echo_a_secret_the_run_holds() {
    let pairs = [("OPENTIDE_API_TOKEN", "AAAAAAAA")];
    for line in ["xxAAAAAAAAAAAAAAAAxx", "--json xxAAAAAAAAAAAAAAAAxx"] {
        let ran = dispatched(line, &pairs, false);
        assert_eq!(ran.code, USAGE_EXIT_CODE, "{line}");
        assert!(
            !ran.stderr.contains("AAAAAAAA") && !ran.stdout.contains("AAAAAAAA"),
            "{line}: {} {}",
            ran.stderr,
            ran.stdout
        );
        // Still an unrecognised subcommand, with the rest of the line kept.
        let shown = format!("{}{}", ran.stderr, ran.stdout);
        assert!(shown.contains("unrecognized subcommand"), "{line}: {shown}");
    }
}

// ---- Ctrl-C and a Datadog job that may remain (#3667) -----------------------

#[test]
fn every_job_that_may_remain_is_named_on_stderr() {
    let names = vec![
        "opentide backtest: Rule one [run-1] (job job-1)".to_owned(),
        "opentide backtest: Rule two [run-1] (job job-2)".to_owned(),
    ];
    let text = jobs_may_remain_text(&names);
    assert_eq!(text.lines().count(), 2, "{text}");
    for name in &names {
        assert!(text.contains(name.as_str()), "{text}");
    }
    assert!(jobs_may_remain_text(&[]).is_empty());
}

#[test]
fn the_first_ctrl_c_says_jobs_are_being_cleaned_up_and_a_second_abandons_them() {
    assert!(cleaning_up_text(&[]).is_empty());
    let text = cleaning_up_text(&["a job".to_owned()]);
    assert!(text.contains("being cancelled and deleted"), "{text}");
    assert!(text.contains("Ctrl-C again"), "{text}");
}

#[test]
fn a_run_with_a_job_to_clean_up_outlives_the_grace_up_to_the_settle_bound() {
    use opentide_connectors::backtest::datadog_jobs::SETTLE_WAIT;
    let job = ["a job".to_owned()];
    // Nothing pending: the grace ends it.
    assert!(!interrupt_grace_over(
        INTERRUPT_GRACE
            .checked_sub(Duration::from_millis(1))
            .unwrap(),
        &[]
    ));
    assert!(interrupt_grace_over(INTERRUPT_GRACE, &[]));
    // A job pending: the settle bound, never longer.
    assert!(!interrupt_grace_over(INTERRUPT_GRACE, &job));
    assert!(!interrupt_grace_over(
        SETTLE_WAIT.checked_sub(Duration::from_millis(1)).unwrap(),
        &job
    ));
    assert!(interrupt_grace_over(SETTLE_WAIT, &job));
}

/// What a command that sends to tenants (`deploy`, `drift fix`) is told of
/// its stream: the machine modes draw no line, `--quiet` keeps a failure's,
/// and a failed rule's error wraps under itself only in `human` mode on a
/// terminal: `plain` mode at one keeps each line whole.
#[test]
fn the_lines_of_a_send_follow_the_mode_the_terminal_and_quiet() {
    // (OPENTIDE_OUTPUT, stderr is a terminal) -> (silent, terminal)
    for (output, tty, silent, terminal) in [
        ("human", true, false, true),
        ("human", false, false, false),
        ("plain", true, false, false),
        ("plain", false, false, false),
        ("json", true, true, false),
        ("json", false, true, false),
    ] {
        for quiet in [false, true] {
            let line = if quiet { "--quiet x" } else { "x" };
            let seen = std::cell::Cell::new(None);
            let result = ran(line, &[("OPENTIDE_OUTPUT", output)], tty, |run, _, _| {
                let lines = run.send_lines();
                seen.set(Some((
                    lines.silent,
                    lines.quiet,
                    lines.terminal,
                    lines.live,
                )));
                Ok(0)
            });
            assert_eq!(result.code, 0, "{output} {tty}");
            assert_eq!(
                seen.get(),
                Some((silent, quiet, terminal, None)),
                "{output} tty={tty} quiet={quiet}"
            );
        }
    }
    // The protocol commands are machine modes too.
    let seen = std::cell::Cell::new(None);
    ran("mcp start", &[], false, |run, _, _| {
        seen.set(Some(run.send_lines().silent));
        Ok(0)
    });
    assert_eq!(seen.get(), Some(true));
}

/// A workspace with `files` (path, text) and an empty rules folder.
fn scratch(files: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    for (name, text) in files {
        let path = dir.path().join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    dir
}

fn at_workspace(dir: &tempfile::TempDir) -> String {
    dir.path().to_string_lossy().into_owned()
}

#[test]
fn ctrl_c_before_a_deploy_command_starts_ends_it_with_130_and_no_output() {
    let ws = scratch(&[]);
    let repo = at_workspace(&ws);
    for command in [
        "deploy replay-state abc123",
        "deploy retire-staging --closed-unmerged 1",
        "deploy --dry-run --all",
    ] {
        // The command answers 130 itself, not only the run around it.
        let answered = std::cell::Cell::new(None);
        let stopped = ran(
            &format!("--json --repo {repo} {command}"),
            &[],
            false,
            |run, out, err| {
                run.host.interrupt.request();
                let code = run.dispatch(out, err)?;
                answered.set(Some(code));
                Ok(code)
            },
        );
        assert_eq!(
            (answered.get(), stopped.code, stopped.stdout.as_str()),
            (Some(INTERRUPTED_EXIT_CODE), INTERRUPTED_EXIT_CODE, ""),
            "{command}: {}",
            stopped.stderr
        );
    }
}

#[test]
fn a_deploy_that_both_reads_all_files_and_selects_some_is_refused() {
    let refused = dispatched("--json deploy --all --uuid u", &[], false);
    assert_eq!(refused.code, USAGE_EXIT_CODE, "{}", refused.stdout);
    assert!(
        refused.stdout.contains("\"argument\":\"--uuid\""),
        "{}",
        refused.stdout
    );
}

#[test]
fn a_share_option_typed_where_it_would_be_lost_is_refused_by_name() {
    for (line, said) in [
        (
            "share --publish --workers 2 targets",
            "--publish, --workers configure `opentide share` itself and would be ignored by \
             `opentide share targets`.",
        ),
        (
            "share --dry-run preview",
            "--dry-run configures `opentide share` itself and would be ignored by `opentide \
             share preview`.",
        ),
        (
            "share --changed retract",
            "--changed configures `opentide share` itself and would be ignored by `opentide \
             share retract`.",
        ),
        (
            "share --target a --workers 2 preview --target b",
            "Pass --target once, before or after `preview`, not both: `opentide share preview` \
             would use only the second.",
        ),
        (
            "share --target a --uuid u push --target b --uuid v",
            "Pass --target, --uuid once, before or after `push`, not both: `opentide share \
             push` would use only the second.",
        ),
    ] {
        let refused = dispatched(&format!("--json {line}"), &[], false);
        assert_eq!(refused.code, USAGE_EXIT_CODE, "{line}: {}", refused.stdout);
        assert!(
            refused.stdout.contains(&format!("\"message\":\"{said}\"")),
            "{line}: {}",
            refused.stdout
        );
    }
}

#[test]
fn migrate_carbon_black_report_is_the_report_command() {
    let ws = scratch(&[]);
    let report = dispatched(
        &format!(
            "--json --repo {} migrate carbon-black-report",
            at_workspace(&ws)
        ),
        &[],
        false,
    );
    assert_eq!(report.code, 0, "{}{}", report.stdout, report.stderr);
    assert!(
        report
            .stdout
            .contains("\"command\":\"migrate carbon-black-report\""),
        "{}{}",
        report.stdout,
        report.stderr
    );
}

/// A rule file below the rules folder is not read; `generate` says so in a
/// log line after its steps, in every mode that runs them.
#[test]
fn generate_logs_the_nested_object_files_after_its_steps() {
    let ws = scratch(&[("objects/rules/old/nested.yaml", "name: n\n")]);
    let repo = at_workspace(&ws);
    for (flags, tty) in [("--json", false), ("", true)] {
        let done = dispatched(&format!("{flags} --repo {repo} generate"), &[], tty);
        let seen = format!("{}{}", done.stderr, done.stdout);
        assert_eq!(done.code, 0, "{seen}");
        let logged = done
            .stderr
            .lines()
            .filter(|line| line.contains("objects/rules/old/nested.yaml"))
            .count();
        assert_eq!(logged, 1, "{flags}: {seen}");
    }
}

#[test]
fn a_job_summary_on_azure_is_announced_on_stdout() {
    let temp = tempfile::tempdir().unwrap();
    let agent = temp.path().to_string_lossy().into_owned();
    let ws = scratch(&[]);
    let done = dispatched(
        &format!(
            "--repo {} validate query --live --platform crowdstrike",
            at_workspace(&ws)
        ),
        &[
            ("TF_BUILD", "True"),
            ("AGENT_TEMPDIRECTORY", agent.as_str()),
            ("OPENTIDE_OUTPUT", "plain"),
        ],
        false,
    );
    let announced: Vec<&str> = done
        .stdout
        .lines()
        .filter(|line| line.starts_with("##vso[task.uploadsummary]"))
        .collect();
    assert_eq!(announced.len(), 1, "{}{}", done.stdout, done.stderr);
    let path = announced[0].trim_start_matches("##vso[task.uploadsummary]");
    assert_eq!(
        std::fs::read_to_string(path).unwrap(),
        "### ✗ opentide validate query --platform crowdstrike\n\nquery validation not supported \
         for crowdstrike\n\n"
    );
}

/// A command that reads the configuration for itself refuses one that does
/// not parse with its message alone: it has no diagnostic to frame.
#[test]
fn a_configuration_refusal_without_diagnostics_prints_its_message_alone() {
    let ws = scratch(&[(".opentide/configurations/paths.toml", "[paths\n")]);
    let refused = dispatched(
        &format!(
            "--repo {} deploy retire-staging --closed-unmerged 1 --forge github",
            at_workspace(&ws)
        ),
        &[("OPENTIDE_OUTPUT", "plain")],
        false,
    );
    assert_ne!(refused.code, 0);
    let seen = format!("{}{}", refused.stdout, refused.stderr);
    assert!(seen.contains("paths.toml"), "{seen}");
    assert!(!seen.contains("-->"), "no source frame: {seen}");
}

#[cfg(unix)]
#[test]
fn a_host_call_is_not_taken_for_the_whole_process() {
    assert_eq!(super::main(&["--version".to_owned()], "9.9.9"), 0);
    assert!(!super::process_ends());
}

/// With `--debug`, a migration logs how many files it changed.
#[test]
fn a_migration_logs_the_files_it_changed() {
    for (command, file, text, event) in [
        (
            "migrate carbon-black-report",
            "objects/rules/r.yaml",
            "name: r\nconfigurations:\n  carbon_black_cloud:\n    report: x\n    query: q\n",
            "Carbon black report migration",
        ),
        (
            "migrate vocab-scope",
            "objects/objectives/o.yaml",
            "name: o\nobjective:\n  signals:\n    - entities:\n        - Process  # implied: Host\n",
            "Vocab scope migration",
        ),
    ] {
        let ws = scratch(&[(file, text)]);
        let done = dispatched(
            &format!("--debug --repo {} {command}", at_workspace(&ws)),
            &[("OPENTIDE_OUTPUT", "plain")],
            false,
        );
        let line = done
            .stderr
            .lines()
            .find(|line| line.contains(event))
            .unwrap_or_else(|| panic!("{command}: {}{}", done.stdout, done.stderr));
        assert!(line.contains("files: 1"), "{line}");
    }
}
