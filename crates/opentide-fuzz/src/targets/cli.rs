//! The `opentide` command line (UC-3.3, #825) and `opentide serve`
//! (UC-3.8, #830).

use arbitrary::Unstructured;

use crate::Target;
use crate::input::rest;

/// The command line's targets.
pub const TARGETS: &[Target] = &[
    Target {
        name: "cli",
        format: 1,
        run: cli_target,
    },
    Target {
        name: "serve",
        format: 1,
        run: serve_target,
    },
];

fn cli_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    cli(rest(u));
    Ok(())
}

fn serve_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    serve(rest(u));
    Ok(())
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
    let argv: Vec<String> = data
        .split(|b| *b == 0)
        .map(|part| String::from_utf8_lossy(part).into_owned())
        .collect();
    let (code, stdout, stderr) = run_cli(&argv);
    assert!(
        !stderr.contains("error[internal]"),
        "{argv:?} crashed: {stderr}"
    );
    assert!(matches!(code, 0..=2), "{argv:?} exited {code}");
    // A JSON-mode run prints one document or nothing on stdout.
    if argv.iter().any(|arg| arg == "--json") && !stdout.is_empty() && !stdout.starts_with(' ') {
        assert!(stdout.ends_with('\n'), "{argv:?}: {stdout}");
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
    let env = opentide_cli::env::Env::from_pairs(isolation());
    let mut out = Vec::new();
    let code = opentide_cli::run(argv, &env, &host, &mut out, &mut err.clone());
    let stderr = err
        .0
        .lock()
        .map(|b| String::from_utf8_lossy(&b).into_owned())
        .unwrap_or_default();
    (code, String::from_utf8_lossy(&out).into_owned(), stderr)
}

/// `opentide serve`'s message reader (UC-3.8, #830): the input is what a
/// client sends on stdin, read as the host reads it (one message a line),
/// and the session is served to its end with runs that run nothing. A panic,
/// an answer that is not one JSON-RPC message on one line, a `-32603`
/// (the loop caught a failure of its own) or a session that does not end
/// is the failure.
pub fn serve(data: &[u8]) {
    for line in serve_session(data) {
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
