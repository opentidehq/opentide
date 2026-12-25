//! A deploy's pending promoted files when the process ends at once (#1653):
//! a second Ctrl-C puts them back, never blocks against a run that holds
//! them, and stops the promotion from writing another. A test binary of its
//! own: the pending files and the process's ending are the process's.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::PathBuf;
use std::sync::mpsc;
use std::time::Duration;

use opentide_cli::app::{Interrupt, on_ctrl_c};
use opentide_cli::commands::deploy_promote::{self, Promoted, Promotion, Stop};
use opentide_cli::commands::deploy_send::Lines;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_compile::json::Json;
use opentide_compile::promotion::Settings;

const STAGING: &str = "name: R\nconfigurations:\n  splunk:\n    status: STAGING\n    query: x\n";

/// One test at a time: they share the pending files and the ending.
static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// A promoted file, pending, in *dir*.
fn pending_file(dir: &std::path::Path, name: &str) -> PathBuf {
    let path = dir.join(name);
    let promoted = STAGING.replace("STAGING", "PRODUCTION");
    std::fs::write(&path, &promoted).unwrap();
    deploy_promote::pending().push(Promoted {
        path: path.clone(),
        original: STAGING.as_bytes().to_vec(),
        promoted: promoted.into_bytes(),
        uuid: None,
    });
    path
}

/// A second Ctrl-C puts the pending files back before the process ends.
#[test]
fn a_second_ctrl_c_puts_the_pending_promotions_back() {
    let _one = ONE_AT_A_TIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let dir = tempfile::tempdir().unwrap();
    let path = pending_file(dir.path(), "a.yaml");
    let interrupt = Interrupt::default();
    assert_eq!(
        on_ctrl_c(&interrupt),
        None,
        "the first only asks the run to stop"
    );
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        STAGING.replace("STAGING", "PRODUCTION")
    );
    assert_eq!(on_ctrl_c(&interrupt), Some(130));
    assert_eq!(std::fs::read_to_string(&path).unwrap(), STAGING);
}

/// A second Ctrl-C while the run holds the pending files (putting them
/// back, about to log) never blocks the run from logging: the handler
/// releases stderr before it waits for them.
#[test]
fn a_second_ctrl_c_never_blocks_a_run_that_holds_the_pending_files() {
    let _one = ONE_AT_A_TIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let dir = tempfile::tempdir().unwrap();
    let path = pending_file(dir.path(), "b.yaml");
    let interrupt = Interrupt::default();
    interrupt.request();
    // The run holds the pending files...
    let held = deploy_promote::pending();
    let handler = {
        let interrupt = interrupt.clone();
        std::thread::spawn(move || on_ctrl_c(&interrupt))
    };
    std::thread::sleep(Duration::from_millis(200));
    // ... and logs, which takes stderr.
    let (done, wrote) = mpsc::channel();
    let logger = std::thread::spawn(move || {
        let _err = std::io::stderr().lock();
        let _ = done.send(());
    });
    let in_time = wrote.recv_timeout(Duration::from_secs(5));
    drop(held);
    logger.join().unwrap();
    assert_eq!(handler.join().unwrap(), Some(130));
    assert!(
        in_time.is_ok(),
        "the run could not log while the handler waited"
    );
    assert_eq!(std::fs::read_to_string(&path).unwrap(), STAGING);
}

/// Once the pending files are put back for the process's end, the
/// promotion writes nothing more.
#[test]
fn a_promotion_writes_nothing_once_the_process_is_ending() {
    let _one = ONE_AT_A_TIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("c.yaml");
    std::fs::write(&path, STAGING).unwrap();
    deploy_promote::restore_pending();
    let settings = Settings {
        enabled: true,
        target: Some("PRODUCTION".into()),
        target_value: Json::Str("PRODUCTION".into()),
        valid: vec!["STAGING".into(), "PRODUCTION".into()],
        non_promotable: vec!["PRODUCTION".into()],
    };
    let paths = vec![path.clone()];
    let lines = Lines {
        sink: std::sync::Arc::new(std::sync::Mutex::new(std::io::sink())),
        console: Console {
            colour: Colour::None,
            width: None,
        },
        silent: true,
        quiet: true,
        progress: false,
        terminal: false,
        live: None,
    };
    let (written, outcome) = deploy_promote::run(
        &Promotion {
            settings: &settings,
            changed: &paths,
            local: &paths,
            debug: false,
        },
        &lines,
    );
    assert!(written.is_empty(), "{written:?}");
    assert!(matches!(outcome, Err(Stop::Failed(_))), "{outcome:?}");
    assert_eq!(std::fs::read_to_string(&path).unwrap(), STAGING);
}

/// Set for a test binary that runs one of these tests as a process of its
/// own: what that child does.
const CHILD: &str = "OPENTIDE_TEST_CHILD";

/// Runs `test` alone in another process of this binary, with `CHILD` set to
/// `role`; on unix, after the shell lines of `setup`.
fn child(test: &str, role: impl AsRef<std::ffi::OsStr>, setup: &str) -> std::process::Output {
    let binary = std::env::current_exe().unwrap();
    let mut command = if setup.is_empty() {
        std::process::Command::new(binary)
    } else {
        let mut shell = std::process::Command::new("sh");
        shell
            .arg("-c")
            .arg(format!("{setup}; exec \"$0\" \"$@\""))
            .arg(binary);
        shell
    };
    let output = command
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env(CHILD, role)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains("1 passed"),
        "{:?}\n{stdout}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

/// A forced exit says of every pending file what became of it: a deleted one
/// is not made again, an edited one is left, and one that does not read is
/// named with the reason.
#[test]
fn a_forced_exit_says_what_it_could_not_put_back() {
    if let Some(dir) = std::env::var_os(CHILD) {
        let dir = PathBuf::from(dir);
        let gone = pending_file(&dir, "gone.yaml");
        std::fs::remove_file(gone).unwrap();
        let edited = pending_file(&dir, "edited.yaml");
        std::fs::write(edited, "edited").unwrap();
        let folder = pending_file(&dir, "folder.yaml");
        std::fs::remove_file(&folder).unwrap();
        std::fs::create_dir(folder).unwrap();
        deploy_promote::restore_pending();
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let output = child(
        "a_forced_exit_says_what_it_could_not_put_back",
        dir.path(),
        "",
    );
    let said = String::from_utf8(output.stderr).unwrap();
    let path = |name: &str| dir.path().join(name).display().to_string();
    let gone = format!(
        "warning: {} was deleted during the deploy, so its status promotion was not undone\n",
        path("gone.yaml")
    );
    assert!(said.contains(&gone), "{said}");
    let edited = format!(
        "error: {} changed during the deploy, so its status promotion was not undone: no \
         tenant received the rule; set its status back before committing\n",
        path("edited.yaml")
    );
    assert!(said.contains(&edited), "{said}");
    let folder = path("folder.yaml");
    let unread = format!(
        "error: could not undo the status promotion of {folder}, which no tenant received: \
         {folder}: "
    );
    assert!(said.contains(&unread), "{said}");
    assert!(!dir.path().join("gone.yaml").exists());
    assert_eq!(
        std::fs::read_to_string(dir.path().join("edited.yaml")).unwrap(),
        "edited"
    );
}

/// The process's threads now.
#[cfg(target_os = "linux")]
fn threads() -> usize {
    std::fs::read_dir("/proc/self/task").unwrap().count()
}

/// With SIGTERM and SIGHUP ignored (`nohup`), the guard takes neither and
/// starts no thread; with their default action it starts the one that waits
/// for them.
#[cfg(target_os = "linux")]
#[test]
fn an_ignored_signal_is_not_taken() {
    if let Some(role) = std::env::var_os(CHILD) {
        let before = threads();
        deploy_promote::guard_termination();
        if role == "ignored" {
            assert_eq!(threads(), before, "no signal to wait for");
            signal_hook::low_level::raise(signal_hook::consts::SIGTERM).unwrap();
            signal_hook::low_level::raise(signal_hook::consts::SIGHUP).unwrap();
        } else {
            assert_eq!(threads(), before + 1, "the thread that waits");
        }
        return;
    }
    child(
        "an_ignored_signal_is_not_taken",
        "ignored",
        "trap '' TERM HUP",
    );
    child("an_ignored_signal_is_not_taken", "default", "");
}

/// The events [`deploy_promote::guard_termination`] logs while the process
/// can open `free` more files: each event's fields.
#[cfg(target_os = "linux")]
fn guarded_with_free_files(free: usize) -> Vec<String> {
    use tracing_subscriber::layer::SubscriberExt as _;

    #[derive(Clone, Default)]
    struct Events(std::sync::Arc<std::sync::Mutex<Vec<String>>>);
    impl<S: tracing::Subscriber> tracing_subscriber::Layer<S> for Events {
        fn on_event(
            &self,
            event: &tracing::Event<'_>,
            _: tracing_subscriber::layer::Context<'_, S>,
        ) {
            struct Fields(String);
            impl tracing::field::Visit for Fields {
                fn record_debug(
                    &mut self,
                    field: &tracing::field::Field,
                    value: &dyn std::fmt::Debug,
                ) {
                    use std::fmt::Write as _;
                    let _ = write!(self.0, "{}={value:?} ", field.name());
                }
            }
            let mut fields = Fields(String::new());
            event.record(&mut fields);
            self.0.lock().unwrap().push(fields.0);
        }
    }
    let events = Events::default();
    let subscriber = tracing_subscriber::registry().with(events.clone());
    tracing::subscriber::with_default(subscriber, || {
        // Every file the process may still open (the shell set the limit).
        let mut open = Vec::new();
        while let Ok(file) = std::fs::File::open("/dev/null") {
            open.push(file);
        }
        open.truncate(open.len() - free);
        deploy_promote::guard_termination();
    });
    events.0.lock().unwrap().clone()
}

/// The signals the process catches, as `/proc/self/status` says.
#[cfg(target_os = "linux")]
fn caught() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let mask = status
        .lines()
        .find_map(|line| line.strip_prefix("SigCgt:"))
        .unwrap();
    u64::from_str_radix(mask.trim(), 16).unwrap()
}

/// Where the signals' actions cannot be read (here: no file can be opened),
/// a process that is not the `opentide` program takes no signal.
#[cfg(target_os = "linux")]
#[test]
fn a_host_takes_no_signal_whose_action_it_cannot_read() {
    if std::env::var_os(CHILD).is_some() {
        let before = (caught(), threads());
        let logged = guarded_with_free_files(0);
        assert_eq!(logged, Vec::<String>::new(), "nothing was to install");
        assert_eq!((caught(), threads()), before);
        return;
    }
    child(
        "a_host_takes_no_signal_whose_action_it_cannot_read",
        "child",
        "ulimit -n 64",
    );
}

/// A guard that cannot be set up is logged and the run goes on. One file is
/// free: enough to read the signals' actions, too few for the pipe the
/// signals arrive on.
#[cfg(target_os = "linux")]
#[test]
fn a_signal_guard_that_cannot_be_set_up_is_a_warning() {
    if std::env::var_os(CHILD).is_some() {
        let before = threads();
        let logged = guarded_with_free_files(1);
        let [warning] = logged.as_slice() else {
            panic!("{logged:?}");
        };
        assert!(
            warning.contains("message=promotion_signal_not_handled "),
            "{warning}"
        );
        assert!(warning.contains("detail=Too many open files"), "{warning}");
        assert_eq!(threads(), before);
        return;
    }
    child(
        "a_signal_guard_that_cannot_be_set_up_is_a_warning",
        "child",
        "ulimit -n 64",
    );
}
