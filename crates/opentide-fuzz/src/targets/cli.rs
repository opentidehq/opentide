//! The `opentide` command line (UC-3.3, #825) and `opentide serve`
//! (UC-3.8, #830).

use arbitrary::Unstructured;

use crate::Target;
use crate::input::rest;

mod fetch;
mod jsonc;
mod mcp;
mod redact;

/// The command line's targets.
pub const TARGETS: &[Target] = &[
    Target {
        name: "cli",
        format: 2,
        run: cli_target,
    },
    Target {
        name: "serve",
        format: 2,
        run: serve_target,
    },
    Target {
        name: "mcp",
        format: 1,
        run: mcp::target,
    },
    Target {
        name: "jsonc",
        format: 1,
        run: jsonc::target,
    },
    Target {
        name: "redact",
        format: 1,
        run: redact::target,
    },
];

/// The variables the command line reads, none of them a credential or a
/// tenant's address: the runs that reach a tenant end in typed errors.
const ENV_NAMES: &[&str] = &[
    "OPENTIDE_OUTPUT",
    "OPENTIDE_LINKS",
    "OPENTIDE_DEBUG",
    "OPENTIDE_PROGRESS",
    "OPENTIDE_LOG_JSON",
    "OPENTIDE_DEFAULT_BRANCH",
    "OPENTIDE_REPO_ROOT",
    "OPENTIDE_TIDE_WORKSPACE",
    "OPENTIDE_DATA_ROOT",
    "OPENTIDE_DIR",
    "OPENTIDE_JSON_INDENT",
    "OPENTIDE_ALLOW_BULK",
    "NO_COLOR",
    "COLUMNS",
    "TERM",
];

/// What a drawn variable is set to: switches, numbers, a path in the
/// workspace, one outside it, and values no variable means.
const ENV_VALUES: &[&str] = &[
    "1",
    "0",
    "true",
    "false",
    "json",
    "text",
    "auto",
    "always",
    "never",
    "",
    "ws",
    ".",
    "..",
    "/nonexistent",
    "4",
    "-1",
    "99999999999999999999",
    "not-a-number",
    "main",
    "dumb",
];

/// The `cli` target, as `format` 2 reads it: one byte (the low bit puts
/// the corpus workspace in the run's folder), a count of 0 to 3 drawn
/// variables (a name and a value each, from the tables above), and then
/// what `format` 1 was: `\0`-separated arguments, all the bytes left.
fn cli_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let workspace = u.arbitrary::<bool>()?;
    let count = u.int_in_range(0..=3)?;
    let mut env = Vec::new();
    for _ in 0..count {
        let name = *u.choose(ENV_NAMES)?;
        let value = *u.choose(ENV_VALUES)?;
        env.push((name.to_owned(), value.to_owned()));
    }
    run_checked(&argv_of(rest(u)), env, workspace);
    Ok(())
}

/// The `serve` target, as `format` 2 reads it: a count of 0 to 7 (0: the
/// input is the client's stdin and nothing else, as `format` 1 read it).
/// With a count, a client that answers `opentide/fetch` runs against a
/// runner that makes tenant requests ([`fetch`]): the drawn runs, the
/// requests they make, and what the client does to each (a good answer,
/// an error, a malformed or a doubled one, one held back or sent early, a
/// cancel, leaving); the rest of the bytes are lines it sends first.
fn serve_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    if u.int_in_range(0..=7)? == 0 {
        serve(rest(u));
        return Ok(());
    }
    // The bytes after the draws are the client's lines; the draws are made
    // first, and read what they need from the front.
    let session_bytes = rest(u);
    let split = session_bytes.len().min(48);
    let (draws, tail) = session_bytes.split_at(split);
    fetch::session(&mut Unstructured::new(draws), tail)
}

/// The `opentide` command line (UC-3.3, #825): `\0`-separated arguments
/// through the whole clap tree, hoisting, the output modes and the usage
/// errors. The run catches its own panics and reports them as a crash
/// (`error[internal]`), so that report is the failure here. Nothing reaches
/// the filesystem but `--repo`'s existence check: no workspace, no home.
///
/// A line can be a server on stdio (`serve`, `mcp start`, `lsp start`),
/// which reads the process's stdin until it closes: nextest gives a test
/// `/dev/null`, and so does the fuzzer, but a shell's open pipe never ends.
pub fn cli(data: &[u8]) {
    run_checked(&argv_of(data), Vec::new(), false);
}

/// `data` as arguments: `\0`-separated, each read lossily.
fn argv_of(data: &[u8]) -> Vec<String> {
    data.split(|b| *b == 0)
        .map(|part| String::from_utf8_lossy(part).into_owned())
        .collect()
}

/// Runs `argv` with the variables `env` adds to the isolation ones, in a
/// folder that holds the corpus workspace when `workspace`, and checks the run.
fn run_checked(argv: &[String], env: Vec<(String, String)>, workspace: bool) {
    let (code, stdout, stderr) = run_cli_in(argv, env, workspace);
    assert!(
        !stderr.contains("error[internal]"),
        "{argv:?} crashed: {stderr}"
    );
    assert!(matches!(code, 0..=2), "{argv:?} exited {code}");
    // `--json` prints one document: stdout is exactly one JSON value, with
    // nothing before or after, whatever the exit code.
    // (After `--` it is an argument, not the option.)
    if argv
        .iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--json")
    {
        json_one_document(argv, code, &stdout);
    }
}

/// `stdout` of a `--json` run parses as exactly one JSON value (serde's
/// reader allows only whitespace around it).
fn json_one_document(argv: &[String], code: i32, stdout: &str) {
    if let Err(error) = serde_json::from_str::<serde_json::Value>(stdout) {
        let shown: String = stdout.chars().take(200).collect();
        crate::known::fail(
            "json_one_document",
            &format!(
                "{argv:?} exited {code} with stdout that is not one JSON document ({error}): {shown:?}"
            ),
        );
    }
}

/// The variables an in-process run holds to stay below its scratch folder:
/// no search for a repository goes above the temporary directory (a
/// `setup hooks` line would otherwise find a checkout above `TMPDIR` and
/// install a hook into it), and git reads no configuration of the host's.
fn isolation() -> [(String, String); 3] {
    let temp = std::env::temp_dir();
    let ceiling = canonical(&temp);
    [
        ("GIT_CEILING_DIRECTORIES".to_owned(), ceiling),
        ("GIT_CONFIG_NOSYSTEM".to_owned(), "1".to_owned()),
        ("GIT_CONFIG_GLOBAL".to_owned(), "/dev/null".to_owned()),
    ]
}

/// `path`, canonical (macOS's `/var` is `/private/var`), as text.
fn canonical(path: &std::path::Path) -> String {
    std::fs::canonicalize(path)
        .unwrap_or_else(|_| path.to_path_buf())
        .to_string_lossy()
        .into_owned()
}

/// Runs `opentide` in-process on `argv` in a scratch folder of its own, which
/// goes when the run ends (a line such as `generate docs` writes files where
/// it runs, and never in the source tree, #931): exit code, stdout, stderr.
pub fn run_cli(argv: &[String]) -> (i32, String, String) {
    run_cli_in(argv, Vec::new(), false)
}

/// [`run_cli`] with `env` set (over the isolation) and, when `workspace`, the
/// corpus workspace (`tests/fixtures/tide_corpus/current`) as the folder it
/// runs in. No credential is ever set, so a run that reaches a tenant ends
/// in a typed error.
pub fn run_cli_in(
    argv: &[String],
    env: Vec<(String, String)>,
    workspace: bool,
) -> (i32, String, String) {
    use std::sync::{Arc, Mutex};
    #[derive(Clone, Default)]
    struct Buffer(Arc<Mutex<Vec<u8>>>);
    impl std::io::Write for Buffer {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            if let Ok(mut buffer) = self.0.lock() {
                buffer.extend_from_slice(bytes);
            }
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let scratch = tempfile::tempdir().ok();
    if workspace && let Some(dir) = &scratch {
        copy_workspace(dir.path());
    }
    let err = Buffer::default();
    let host = opentide_cli::Host {
        version: "0.0.0".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: Arc::new(Mutex::new(err.clone())),
        cwd: scratch.as_ref().map(|dir| dir.path().to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let env = opentide_cli::env::Env::from_pairs(isolation().into_iter().chain(env));
    let mut out = Vec::new();
    let code = opentide_cli::run(argv, &env, &host, &mut out, &mut err.clone());
    let stderr = err
        .0
        .lock()
        .map(|b| String::from_utf8_lossy(&b).into_owned())
        .unwrap_or_default();
    (code, String::from_utf8_lossy(&out).into_owned(), stderr)
}

/// The corpus workspace (the CLI end-to-end suite's, in the objects' default
/// folders) copied into `to`.
pub fn copy_workspace(to: &std::path::Path) {
    fn copy(from: &std::path::Path, to: &std::path::Path) {
        if std::fs::create_dir_all(to).is_err() {
            return;
        }
        let Ok(entries) = std::fs::read_dir(from) else {
            return;
        };
        for entry in entries.flatten() {
            let target = to.join(entry.file_name());
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                copy(&entry.path(), &target);
            } else {
                let _copied = std::fs::copy(entry.path(), target);
            }
        }
    }
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/tide_corpus/current");
    copy(&source, to);
}

/// `opentide serve`'s message reader (UC-3.8, #830): the input is what a
/// client sends on stdin, read as the host reads it (one message a line),
/// and the session is served to its end with runs that run nothing. A panic,
/// an answer that is not one JSON-RPC message on one line, a `-32603`
/// (the loop caught a failure of its own) or a session that does not end
/// is the failure.
pub fn serve(data: &[u8]) {
    for line in serve_session(data) {
        check_line(&line);
    }
}

/// One message the server wrote: one line, a JSON-RPC message, no internal error.
pub fn check_line(line: &str) {
    assert!(!line.contains('\n'), "{line}");
    assert!(
        line.starts_with("{\"jsonrpc\":\"2.0\","),
        "not a JSON-RPC message: {line}"
    );
    assert!(
        !line.contains("\"code\":-32603"),
        "an internal error: {line}"
    );
}

/// Serves `data` as a session's input with [`NoRuns`]; every message written.
pub fn serve_session(data: &[u8]) -> Vec<String> {
    use opentide_cli::serve::{Server, Writer};
    use std::sync::{Arc, Mutex};
    let written = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&written);
    let write: Writer = Box::new(move |line: &str| {
        if let Ok(mut lines) = sink.lock() {
            lines.push(line.to_owned());
        }
        Ok(())
    });
    let server = Server::new(write, Arc::new(NoRuns), "0.0.0");
    opentide_cli::serve::read_lines(data, &server);
    assert!(server.serve(&|| false), "the session did not end");
    drop(server);
    written
        .lock()
        .map(|lines| lines.clone())
        .unwrap_or_default()
}

/// A runner that runs nothing: each run answers `{"ok": true}`.
pub struct NoRuns;

impl opentide_cli::serve::Runner for NoRuns {
    fn plan(&self, request: &opentide_cli::serve::RunRequest) -> opentide_cli::serve::Plan {
        let words: Vec<String> = request.argv.iter().take(1).cloned().collect();
        opentide_cli::serve::Plan {
            refused: opentide_cli::serve::runner::refusal(&words),
            keep: opentide_cli::serve::runner::keeps_workspace(&words, &request.argv),
            words,
            rust: None,
        }
    }

    fn run(
        &self,
        _: &opentide_cli::serve::RunRequest,
        plan: &opentide_cli::serve::Plan,
        job: &std::sync::Arc<opentide_cli::serve::Job>,
        _: opentide_cli::serve::EventSink,
    ) -> opentide_cli::serve::RunOutcome {
        job.finish();
        match &plan.refused {
            Some(message) => opentide_cli::serve::runner::usage(&plan.words, message),
            None => opentide_cli::serve::runner::document(&plan.words, "{\"ok\": true}", 0),
        }
    }

    fn interrupt(&self) {}

    fn invalidate(&self, _: &[String]) {}
}
