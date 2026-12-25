//! `opentide serve`'s protocol (UC-3.8, #830): the scenarios the Python host
//! was held to (the Python suite's serve tests, vscode-extension's
//! `fake-opentide.mjs`), on the Rust host, and the `serve` session of
//! `tests/golden/cases.toml` held to its snapshots.
//!
//! The runs that reach the process's warm workspaces and its one run in
//! progress take [`SESSION`] first: those are process-wide.

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken recording is a failure"
)]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/replay.rs"]
mod replay;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use opentide_cli::json::Json;
use opentide_cli::serve::runner::{failure, keeps_workspace, refusal};
use opentide_cli::serve::{
    EventSink, HostRunner, Job, Plan, RunOutcome, RunRequest, Runner, Server, Writer,
    commands_digest,
};

const TIMEOUT: Duration = Duration::from_secs(120);

/// The process's warm workspaces and its run in progress.
static SESSION: Mutex<()> = Mutex::new(());

fn session() -> MutexGuard<'static, ()> {
    SESSION.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A client of a [`Server`] serving on its own thread.
struct Client {
    server: Server,
    lines: Receiver<String>,
    notifications: Vec<Json>,
    serving: Option<std::thread::JoinHandle<bool>>,
    next: i64,
}

impl Client {
    fn new(runner: Arc<dyn Runner>) -> Client {
        Client::with_writer(runner, |_| Ok(()))
    }

    fn with_writer(
        runner: Arc<dyn Runner>,
        check: impl Fn(usize) -> std::io::Result<()> + Send + Sync + 'static,
    ) -> Client {
        let (sender, lines) = channel();
        let sender = Mutex::new(sender);
        let written = AtomicUsize::new(0);
        let write: Writer = Box::new(move |line: &str| {
            check(written.fetch_add(1, Ordering::SeqCst))?;
            assert!(!line.contains('\n'), "{line}");
            let _ignored = sender
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .send(line.to_owned());
            Ok(())
        });
        let server = Server::new(write, runner, "0.28.1");
        Client {
            server,
            lines,
            notifications: Vec::new(),
            serving: None,
            next: 0,
        }
    }

    fn start(mut self) -> Client {
        let server = self.server.clone();
        self.serving = Some(std::thread::spawn(move || server.serve(&|| false)));
        self
    }

    fn send(&self, line: &str) {
        self.server.receive(line.as_bytes());
    }

    fn message(&self) -> Json {
        let line = self.lines.recv_timeout(TIMEOUT).unwrap();
        let message = Json::parse(&line).unwrap();
        assert_eq!(message.get("jsonrpc"), Some(&Json::str("2.0")));
        message
    }

    fn request(&mut self, method: &str, params: &str) -> i64 {
        self.next += 1;
        self.send(&format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"{method}\",\"params\":{params}}}",
            self.next
        ));
        self.next
    }

    fn answer(&mut self, id: i64) -> Json {
        loop {
            let message = self.message();
            if message.get("method").is_some() {
                self.notifications.push(message);
                continue;
            }
            assert_eq!(message.get("id"), Some(&Json::Int(id)), "{message:?}");
            return message;
        }
    }

    fn call(&mut self, method: &str, params: &str) -> Json {
        let id = self.request(method, params);
        self.answer(id)
    }

    fn run(&mut self, params: &str) -> Json {
        let answer = self.call("run", params);
        answer.get("result").cloned().unwrap()
    }

    fn stop(mut self) -> bool {
        self.send("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
        self.serving.take().unwrap().join().unwrap()
    }
}

fn exit_code(result: &Json) -> &Json {
    result.get("exit_code").unwrap()
}

fn failure_code(result: &Json) -> Option<&Json> {
    result.get("document")?.get("failure")?.get("code")
}

/// A runner that runs nothing: it records each run and answers `{"ok": true}`,
/// or as `behaviour` says.
#[derive(Default)]
struct Recording {
    calls: Mutex<Vec<Vec<String>>>,
    interrupts: AtomicUsize,
    interrupted: AtomicBool,
    started: AtomicBool,
    /// Runs block until interrupted.
    block: bool,
    /// Runs panic.
    panic: bool,
    /// Called while a run is planned: it has left the queue and not started.
    while_planning: Mutex<Option<Box<dyn FnOnce() + Send>>>,
    /// A run returns, then waits for `release` before answering.
    hold_after_return: Option<Arc<AtomicBool>>,
}

impl Runner for Recording {
    fn plan(&self, request: &RunRequest) -> Plan {
        if let Some(act) = self.while_planning.lock().unwrap().take() {
            act();
        }
        let words: Vec<String> = request.argv.iter().take(1).cloned().collect();
        Plan {
            refused: refusal(&words),
            keep: keeps_workspace(&words, &request.argv),
            words,
            rust: None,
        }
    }

    fn run(&self, request: &RunRequest, plan: &Plan, job: &Arc<Job>, _: EventSink) -> RunOutcome {
        self.calls.lock().unwrap().push(request.argv.clone());
        assert!(!self.panic, "the runner exploded");
        if self.block {
            self.started.store(true, Ordering::SeqCst);
            while !self.interrupted.load(Ordering::SeqCst) {
                std::thread::sleep(Duration::from_millis(5));
            }
            job.finish();
            return failure(&plan.words, "Interrupted", 130);
        }
        let cancelled = job.finish();
        // `started` is set only now, after `finish`: a test that cancels once
        // it sees `started` cancels a run that has already returned, which is
        // what `hold_after_return` tests (set before `finish`, a cancel could
        // land first, and the run would rightly report itself cancelled).
        self.started.store(true, Ordering::SeqCst);
        if let Some(release) = &self.hold_after_return {
            while !release.load(Ordering::SeqCst) {
                std::thread::sleep(Duration::from_millis(5));
            }
        }
        assert!(!cancelled || self.hold_after_return.is_none());
        RunOutcome::Built {
            document: Json::object([
                ("ok", Json::Bool(true)),
                ("command", Json::str(plan.words.join(" "))),
            ]),
            exit_code: 0,
        }
    }

    fn interrupt(&self) {
        self.interrupts.fetch_add(1, Ordering::SeqCst);
        self.interrupted.store(true, Ordering::SeqCst);
    }

    fn invalidate(&self, _: &[String]) {}
}

fn wait_for(flag: &AtomicBool) {
    let deadline = std::time::Instant::now() + TIMEOUT;
    while !flag.load(Ordering::SeqCst) {
        assert!(std::time::Instant::now() < deadline, "timed out");
        std::thread::sleep(Duration::from_millis(5));
    }
}

// --- the protocol ----------------------------------------------------------------------

#[test]
fn protocol_problems_are_json_rpc_errors() {
    let mut client = Client::new(Arc::new(Recording::default())).start();
    let code = |message: &Json| message.get("error").unwrap().get("code").cloned().unwrap();
    client.send("{not json");
    let parse = client.message();
    assert_eq!(code(&parse), Json::Int(-32700));
    assert_eq!(parse.get("id"), Some(&Json::Null));
    assert_eq!(
        parse.get("error").unwrap().get("message"),
        Some(&Json::str(
            "Parse error: key must be a string at line 1 column 2"
        ))
    );
    // Every malformed line is -32700 with the place serde_json found the fault at.
    for (line, place) in [
        ("not json", "line 1 column 2"),
        ("%", "line 1 column 1"),
        ("{\"a\": 1,}", "line 1 column 9"),
        ("{} x", "line 1 column 4"),
        ("\u{feff}{}", "line 1 column 1"),
    ] {
        client.send(line);
        let parse = client.message();
        assert_eq!(code(&parse), Json::Int(-32700), "{line:?}");
        assert_eq!(parse.get("id"), Some(&Json::Null), "{line:?}");
        let message = parse.get("error").unwrap().get("message").unwrap();
        let message = message.as_str().unwrap();
        assert!(message.starts_with("Parse error: "), "{message}");
        assert!(message.ends_with(place), "{line:?}: {message}");
    }
    let deep = "[".repeat(100_000);
    client.send(&deep);
    assert_eq!(code(&client.message()), Json::Int(-32700));
    client.send("[]");
    assert_eq!(code(&client.message()), Json::Int(-32600));
    client.send("{\"jsonrpc\":\"2.0\",\"id\":7}");
    let no_method = client.message();
    assert_eq!(code(&no_method), Json::Int(-32600));
    assert_eq!(no_method.get("id"), Some(&Json::Int(7)));
    assert_eq!(code(&client.call("nope", "{}")), Json::Int(-32601));
    for params in [
        "null",
        "{}",
        "{\"argv\":[]}",
        "{\"argv\":\"validate\"}",
        "{\"argv\":[1]}",
        "{\"argv\":[\"--json\"]}",
        "{\"argv\":[\"info\"],\"env\":{\"A\":1}}",
    ] {
        assert_eq!(
            code(&client.call("run", params)),
            Json::Int(-32602),
            "{params}"
        );
    }
    client.send("{\"jsonrpc\":\"2.0\",\"method\":\"unknown/notification\"}");
    client.send("   ");
    assert_eq!(
        exit_code(&client.run("{\"argv\":[\"explain\",\"vocab_unknown\"]}")),
        &Json::Int(0)
    );
    assert!(client.stop());
}

#[test]
fn shutdown_then_exit_ends_the_loop() {
    let mut client = Client::new(Arc::new(Recording::default())).start();
    assert_eq!(
        client.call("shutdown", "{}").get("result"),
        Some(&Json::Null)
    );
    let refused = client.call("run", "{\"argv\":[\"info\"]}");
    assert_eq!(
        refused.get("error").unwrap().get("code"),
        Some(&Json::Int(-32600))
    );
    assert!(client.stop());
}

#[test]
fn protocol_commands_are_refused_as_usage_errors() {
    let runner = HostRunner::new(Vec::new(), PathBuf::from("."), "0.28.1");
    let mut client = Client::new(Arc::new(runner)).start();
    for argv in [
        "[\"serve\"]",
        "[\"mcp\",\"start\"]",
        "[\"lsp\",\"start\"]",
        "[\"tui\"]",
    ] {
        let result = client.run(&format!("{{\"argv\":{argv}}}"));
        assert_eq!(exit_code(&result), &Json::Int(2), "{argv}");
        assert_eq!(failure_code(&result), Some(&Json::str("usage_error")));
    }
    assert!(client.stop());
}

#[test]
fn requests_are_answered_in_order() {
    let mut client = Client::new(Arc::new(Recording::default())).start();
    let ids: Vec<i64> = (0..5)
        .map(|_| client.request("run", "{\"argv\":[\"explain\",\"x\"]}"))
        .collect();
    let answered: Vec<Json> = (0..5)
        .map(|_| client.message().get("id").cloned().unwrap())
        .collect();
    assert_eq!(answered, ids.into_iter().map(Json::Int).collect::<Vec<_>>());
    assert!(client.stop());
}

#[test]
fn queued_runs_do_not_run_after_exit_or_the_end_of_input() {
    for ending in ["exit", "close"] {
        let runner = Arc::new(Recording::default());
        let mut client = Client::new(runner.clone());
        for id in 1..=3 {
            client.send(&format!(
                "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"run\",\"params\":{{\"argv\":[\"deploy\",\"--strategy\",\"PRODUCTION\"]}}}}"
            ));
        }
        if ending == "exit" {
            client.send("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
        } else {
            client.server.close_input();
        }
        assert!(client.server.serve(&|| false));
        assert!(runner.calls.lock().unwrap().is_empty());
        for id in 1..=3 {
            let answer = client.answer(id);
            let result = answer.get("result").unwrap();
            assert_eq!(exit_code(result), &Json::Int(130));
            assert_eq!(failure_code(result), Some(&Json::str("interrupted")));
            assert_eq!(
                result.get("document").unwrap().get("command"),
                Some(&Json::str("deploy"))
            );
        }
        client.next = 0;
    }
}

#[test]
fn a_client_that_disconnects_ends_the_session() {
    let runner = Arc::new(Recording::default());
    let client = Client::with_writer(runner.clone(), |written| {
        if written == 0 {
            Ok(())
        } else {
            Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe))
        }
    });
    for id in 1..=3 {
        client.send(&format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"run\",\"params\":{{\"argv\":[\"validate\"]}}}}"
        ));
    }
    // No exit and no end of input: the failed write alone ends the session.
    assert!(client.server.serve(&|| false));
    assert_eq!(client.message().get("id"), Some(&Json::Int(1)));
    // The run whose answer could not be written was the last one to run.
    assert_eq!(runner.calls.lock().unwrap().len(), 2);
}

#[test]
fn ctrl_c_ends_the_loop() {
    let client = Client::new(Arc::new(Recording::default()));
    assert!(!client.server.serve(&|| true));
}

// --- cancel and crash ------------------------------------------------------------------

#[test]
fn cancel_interrupts_the_run_in_progress_and_it_answers_130() {
    let runner = Arc::new(Recording {
        block: true,
        ..Recording::default()
    });
    let mut client = Client::new(runner.clone()).start();
    let id = client.request("run", "{\"argv\":[\"validate\"]}");
    wait_for(&runner.started);
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{{\"id\":{id}}}}}"
    ));
    let result = client.answer(id).get("result").cloned().unwrap();
    assert_eq!(exit_code(&result), &Json::Int(130));
    assert_eq!(failure_code(&result), Some(&Json::str("interrupted")));
    assert_eq!(runner.interrupts.load(Ordering::SeqCst), 1);
    assert!(client.stop());
}

/// #4998: a run that has left the queue and not started yet is cancelled by a
/// cancel that comes just then, as it is by `exit`.
#[test]
fn a_cancel_that_comes_as_a_run_starts_is_not_lost() {
    for line in [
        r#"{"jsonrpc":"2.0","method":"$/cancelRequest","params":{"id":1}}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ] {
        let runner = Arc::new(Recording::default());
        let mut client = Client::new(Arc::clone(&runner) as Arc<dyn Runner>);
        let server = client.server.clone();
        *runner.while_planning.lock().unwrap() =
            Some(Box::new(move || server.receive(line.as_bytes())));
        client = client.start();
        let result = client.run("{\"argv\":[\"slow\"]}");
        assert_eq!(exit_code(&result), &Json::Int(130), "{line}");
        assert_eq!(failure_code(&result), Some(&Json::str("interrupted")));
        assert!(runner.calls.lock().unwrap().is_empty(), "it ran: {line}");
        assert!(client.stop());
    }
}

/// #4998: a cancel reaches the interrupt a run's command watches, whether the
/// command has started or not; one that comes after it returned does not.
#[test]
fn a_cancel_requests_the_interrupt_of_its_job() {
    let job = Job::default();
    assert!(!job.interrupt().requested());
    assert!(job.cancel());
    assert!(job.interrupt().requested());
    let returned = Job::default();
    returned.finish();
    assert!(!returned.cancel());
    assert!(!returned.interrupt().requested());
}

#[test]
fn cancelling_a_queued_run_answers_130_without_running_it() {
    let runner = Arc::new(Recording {
        block: true,
        ..Recording::default()
    });
    let mut client = Client::new(runner.clone()).start();
    let first = client.request("run", "{\"argv\":[\"validate\"]}");
    wait_for(&runner.started);
    let second = client.request("run", "{\"argv\":[\"explain\",\"x\"]}");
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{{\"id\":{second}}}}}"
    ));
    assert_eq!(client.server.pending_cancels(), 1);
    // A cancel names the queued run, not the running one: release it.
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{{\"id\":{first}}}}}"
    ));
    assert_eq!(
        exit_code(client.answer(first).get("result").unwrap()),
        &Json::Int(130)
    );
    let queued = client.answer(second).get("result").cloned().unwrap();
    assert_eq!(exit_code(&queued), &Json::Int(130));
    assert_eq!(
        queued.get("document").unwrap().get("command"),
        Some(&Json::str("explain")),
        "a cancelled run names its command"
    );
    assert_eq!(runner.calls.lock().unwrap().len(), 1);
    assert_eq!(client.server.pending_cancels(), 0);
    assert!(client.stop());
}

#[test]
fn a_cancel_after_the_command_returned_keeps_its_answer() {
    let release = Arc::new(AtomicBool::new(false));
    let runner = Arc::new(Recording {
        hold_after_return: Some(Arc::clone(&release)),
        ..Recording::default()
    });
    let mut client = Client::new(runner.clone()).start();
    let id = client.request("run", "{\"argv\":[\"explain\",\"x\"]}");
    wait_for(&runner.started);
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{{\"id\":{id}}}}}"
    ));
    release.store(true, Ordering::SeqCst);
    let result = client.answer(id).get("result").cloned().unwrap();
    assert_eq!(exit_code(&result), &Json::Int(0));
    assert_eq!(runner.interrupts.load(Ordering::SeqCst), 0);
    assert!(client.stop());
}

#[test]
fn a_cancel_for_a_finished_or_unknown_run_changes_nothing() {
    let mut client = Client::new(Arc::new(Recording::default())).start();
    let id = client.request("run", "{\"argv\":[\"explain\",\"x\"]}");
    assert_eq!(
        exit_code(client.answer(id).get("result").unwrap()),
        &Json::Int(0)
    );
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{{\"id\":{id}}}}}"
    ));
    client.send(
        "{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":\"never-sent\"}}",
    );
    assert_eq!(client.server.pending_cancels(), 0);
    // A later request that reuses the id runs.
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"run\",\"params\":{{\"argv\":[\"explain\",\"x\"]}}}}"
    ));
    assert_eq!(
        exit_code(client.answer(id).get("result").unwrap()),
        &Json::Int(0)
    );
    assert!(client.stop());
}

#[test]
fn an_internal_failure_is_answered_and_the_server_keeps_serving() {
    let runner = Arc::new(Recording {
        panic: true,
        ..Recording::default()
    });
    let mut client = Client::new(runner).start();
    let answer = client.call("run", "{\"argv\":[\"validate\"]}");
    let error = answer.get("error").unwrap();
    assert_eq!(error.get("code"), Some(&Json::Int(-32603)));
    assert_eq!(error.get("message"), Some(&Json::str("Internal error")));
    assert_eq!(
        client.call("shutdown", "{}").get("result"),
        Some(&Json::Null)
    );
    assert!(client.stop());
}

// --- runs on the Rust implementation ----------------------------------------------------

fn workspace(name: &str) -> (tempfile::TempDir, PathBuf) {
    let root = replay::case_root();
    let ws = std::fs::canonicalize(root.path()).unwrap().join("ws");
    std::fs::create_dir_all(&ws).unwrap();
    replay::fixture(name, &ws);
    (root, ws)
}

fn host(ws: &Path) -> Client {
    let base = vec![
        ("OPENTIDE_JSON_INDENT".to_owned(), "0".to_owned()),
        ("NO_COLOR".to_owned(), "1".to_owned()),
        ("HOME".to_owned(), ws.display().to_string()),
        (
            "XDG_STATE_HOME".to_owned(),
            ws.join(".state").display().to_string(),
        ),
    ];
    Client::new(Arc::new(HostRunner::new(base, ws.to_path_buf(), "0.28.1"))).start()
}

#[test]
fn initialize_names_the_protocol_version_and_command_tree() {
    let _session = session();
    let (_root, ws) = workspace("none");
    let mut client = host(&ws);
    let result = client
        .call("initialize", "{}")
        .get("result")
        .cloned()
        .unwrap();
    let commands = client.run("{\"argv\":[\"commands\"]}");
    let digest = commands_digest(commands.get("document").unwrap());
    assert_eq!(
        result,
        Json::object([
            ("protocol", Json::Int(1)),
            ("version", Json::str("0.28.1")),
            ("commands_digest", Json::str(digest)),
        ])
    );
    assert!(client.stop());
}

#[test]
fn a_rust_run_answers_its_document_warm_and_with_progress() {
    let _session = session();
    opentide_cli::embed::clear_workspaces();
    let (_root, ws) = workspace("tide-corpus");
    let mut client = host(&ws);
    let id = client.request("run", "{\"argv\":[\"validate\"]}");
    let cold = client.answer(id).get("result").cloned().unwrap();
    assert_eq!(
        cold.get("document").unwrap().get("command"),
        Some(&Json::str("validate"))
    );
    let events: Vec<&Json> = client
        .notifications
        .iter()
        .filter(|n| n.get("method") == Some(&Json::str("progress")))
        .map(|n| n.get("params").unwrap())
        .collect();
    assert!(!events.is_empty());
    assert!(
        events
            .iter()
            .all(|params| params.get("id") == Some(&Json::Int(id)))
    );
    let before = opentide_cli::embed::workspace_stats();
    assert_eq!(before.kept, 1);
    let warm = client.run("{\"argv\":[\"validate\"]}");
    assert_eq!(opentide_cli::embed::workspace_stats().hits, before.hits + 1);
    assert_eq!(exit_code(&warm), exit_code(&cold));
    // A run that may write drops the warm workspaces.
    let fixed = client.run("{\"argv\":[\"validate\",\"--fix\"]}");
    assert!(fixed.get("document").is_some());
    assert_eq!(opentide_cli::embed::workspace_stats().kept, 0);
    assert!(client.stop());
}

#[test]
fn a_run_in_a_missing_directory_fails() {
    let _session = session();
    let (_root, ws) = workspace("none");
    let mut client = host(&ws);
    let missing = ws.join("missing");
    let result = client.run(&format!(
        "{{\"argv\":[\"info\"],\"cwd\":{}}}",
        opentide_cli::serve::runner::compact(&Json::str(missing.display().to_string()))
    ));
    assert_eq!(exit_code(&result), &Json::Int(1));
    assert_eq!(failure_code(&result), Some(&Json::str("command_failed")));
    assert_eq!(
        result.get("document").unwrap().get("message"),
        Some(&Json::str(format!(
            "cannot run in the working directory {}: {}",
            missing.display(),
            std::fs::metadata(&missing).unwrap_err()
        )))
    );
    assert!(client.stop());
}

#[test]
fn a_run_in_a_directory_that_is_a_file_says_so() {
    let _session = session();
    let (_root, ws) = workspace("none");
    let file = ws.join("notes.txt");
    std::fs::write(&file, "x").unwrap();
    let mut client = host(&ws);
    let result = client.run(&format!(
        "{{\"argv\":[\"info\"],\"cwd\":{}}}",
        opentide_cli::serve::runner::compact(&Json::str(file.display().to_string()))
    ));
    assert_eq!(exit_code(&result), &Json::Int(1));
    assert_eq!(
        result.get("document").unwrap().get("message"),
        Some(&Json::str(format!(
            "cannot run in the working directory {}: not a directory",
            file.display()
        )))
    );
    assert!(client.stop());
}

/// A warm workspace tells a changed file by its time and size: an edit that
/// keeps both is seen once the client names the file in `invalidate`.
#[test]
fn an_invalidated_file_is_read_again_by_the_next_run() {
    let _session = session();
    opentide_cli::embed::clear_workspaces();
    let (_root, ws) = workspace("tide-corpus");
    let mut client = host(&ws);
    let validate = "{\"argv\":[\"validate\"]}";
    let cold = client.run(validate);
    assert_eq!(exit_code(&cold), &Json::Int(0));
    let file = std::fs::read_dir(ws.join("objects/rules"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .min()
        .unwrap();
    let written = std::fs::metadata(&file).unwrap().modified().unwrap();
    let text = std::fs::read_to_string(&file).unwrap();
    assert!(text.contains("rule::1.0"), "{text}");
    std::fs::write(&file, text.replace("rule::1.0", "rule::9.9")).unwrap();
    let handle = std::fs::File::options().write(true).open(&file).unwrap();
    handle.set_modified(written).unwrap();
    drop(handle);
    client.send("{\"jsonrpc\":\"2.0\",\"method\":\"invalidate\",\"params\":{\"paths\":[]}}");
    assert_eq!(exit_code(&client.run(validate)), &Json::Int(0));
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"invalidate\",\"params\":{{\"paths\":[{}]}}}}",
        opentide_cli::serve::runner::compact(&Json::str(file.display().to_string()))
    ));
    assert_eq!(exit_code(&client.run(validate)), &Json::Int(1));
    assert!(client.stop());
}

#[test]
fn a_rust_run_cancelled_before_it_started_answers_130_unrun() {
    let _session = session();
    opentide_cli::embed::clear_workspaces();
    let (_root, ws) = workspace("tide-corpus");
    let runner = HostRunner::new(Vec::new(), ws.clone(), "0.28.1");
    let request = RunRequest {
        argv: vec!["info".into()],
        ..RunRequest::default()
    };
    let plan = runner.plan(&request);
    assert!(plan.keep && plan.rust.is_some());
    let job = Arc::new(Job::default());
    assert!(job.cancel(), "a run not yet returned is interrupted");
    let opens = opentide_cli::embed::workspace_stats().opens;
    let outcome = runner.run(&request, &plan, &job, Arc::new(|_| {}));
    let document = outcome.document();
    assert_eq!(document.get("exit_code"), Some(&Json::Int(130)));
    assert_eq!(document.get("command"), Some(&Json::str("info")));
    assert_eq!(opentide_cli::embed::workspace_stats().opens, opens);
    assert!(!job.cancel(), "a cancel after the run changes nothing");
}

/// `tests/golden/cases.toml`'s `serve` session (`initialize`, two runs, a
/// refused run, protocol errors, `shutdown`, `exit`) on each of its
/// fixtures, held to `tests/cli_snapshots/serve/plain__<fixture>__session.snap`
/// (`cargo insta review` to change one): every line the server wrote, in
/// order, with the run's folder as `<WS>` and the commands digest masked (and
/// checked against the digest of today's `commands` document).
#[test]
fn the_serve_session_is_held_to_its_snapshots() {
    let _session = session();
    let manifest: toml::Table = toml::from_str(
        &std::fs::read_to_string(replay::repo().join("tests/golden/cases.toml")).unwrap(),
    )
    .unwrap();
    let case = manifest["case"]
        .as_array()
        .unwrap()
        .iter()
        .find(|case| case["command"].as_str() == Some("serve") && case.get("input").is_some())
        .unwrap();
    let input = case["input"].as_str().unwrap();
    let fixtures: Vec<&str> = case["fixtures"]
        .as_array()
        .unwrap()
        .iter()
        .map(|fixture| fixture.as_str().unwrap())
        .collect();
    assert_eq!(fixtures, ["tide-corpus", "vscode"]);
    for fixture in fixtures {
        let (_root, ws) = workspace(fixture);
        let (sender, lines) = channel();
        let sender = Mutex::new(sender);
        let write: Writer = Box::new(move |line: &str| {
            let _ignored = sender.lock().unwrap().send(format!("{line}\n"));
            Ok(())
        });
        let base = vec![("HOME".to_owned(), ws.display().to_string())];
        let server = Server::new(
            write,
            Arc::new(HostRunner::new(base, ws.clone(), "0.28.1")),
            "0.28.1",
        );
        // The reading thread takes every line before the first run starts.
        opentide_cli::serve::read_lines(input.as_bytes(), &server);
        assert!(server.serve(&|| false));
        drop(server);
        let output: String = lines.try_iter().collect();
        let output = output.replace(&ws.display().to_string(), "<WS>");
        // The digest changes with every help edit: the snapshot masks it, and
        // the test holds it to the digest of the `commands` document today.
        let today = commands_digest(
            host(&ws)
                .run("{\"argv\":[\"commands\"]}")
                .get("document")
                .unwrap(),
        );
        let digest = format!("\"commands_digest\":\"{today}\"");
        assert_eq!(output.matches(&digest).count(), 1, "{fixture}: {output}");
        let output = output.replace(&digest, "\"commands_digest\":\"<COMMANDS_DIGEST>\"");
        let mut settings = insta::Settings::clone_current();
        settings.set_snapshot_path(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cli_snapshots/serve"),
        );
        settings.set_prepend_module_to_snapshot(false);
        settings.set_omit_expression(true);
        settings.set_description(format!("serve/plain/{fixture}/session"));
        settings.bind(|| {
            insta::assert_snapshot!(format!("plain__{fixture}__session"), output);
        });
    }
}
