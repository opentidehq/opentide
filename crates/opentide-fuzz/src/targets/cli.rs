//! The `opentide` command line (UC-3.3, #825) and `opentide serve`
//! (UC-3.8, #830).

use arbitrary::Unstructured;

use crate::Target;
use crate::input::rest;

mod fetch;
mod jsonc;
mod mcp;
mod mcp_protocol;
mod redact;

/// The command line's targets.
pub const TARGETS: &[Target] = &[
    Target {
        name: "cli",
        format: 3,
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
        name: "mcp_protocol",
        format: 1,
        run: mcp_protocol::protocol,
    },
    Target {
        name: "mcp_framing",
        format: 1,
        run: mcp_protocol::framing,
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

/// Variables named like secrets, which the command line must never print the
/// value of (it holds them in its redactor).
const CREDENTIAL_NAMES: &[&str] = &[
    "OPENTIDE_API_TOKEN",
    "OPENTIDE_GITLAB_TOKEN",
    "AZURE_CLIENT_SECRET",
    "SPLUNK_PASSWORD",
    "MY_API_KEY",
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

/// The `cli` target, as `format` 3 reads it: one byte (the low bit puts a
/// generated workspace in the run's folder), then, with the bit, a length
/// byte and that many bytes the workspace is drawn from
/// ([`crate::generate::workspace`]: so a run's workspace does not move with
/// its arguments), a count of 0 to 3 drawn variables (a name and a value
/// each, from the tables above), and then what `format` 1 was:
/// `\0`-separated arguments, all the bytes left. `format` 2 put the static
/// corpus workspace in the folder instead and took no length byte; a seed
/// with the bit clear reads the same under both.
fn cli_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let generated = if u.arbitrary::<bool>()? {
        let length = usize::from(u.arbitrary::<u8>()?).min(u.len());
        let bytes = u.bytes(length)?;
        let mut drawing = Unstructured::new(bytes);
        Some(crate::generate::workspace::workspace(
            &mut crate::generate::Draw::new(&mut drawing),
        ))
    } else {
        None
    };
    let count = u.int_in_range(0..=3)?;
    let mut env = Vec::new();
    for _ in 0..count {
        let name = *u.choose(ENV_NAMES)?;
        let value = *u.choose(ENV_VALUES)?;
        env.push((name.to_owned(), value.to_owned()));
    }
    // Up to two credentials, in variables named like secrets, with generated
    // values: nothing the run prints may hold one.
    let mut planted: Vec<(&str, String)> = Vec::new();
    for _ in 0..u.int_in_range(0..=2)? {
        let name = *u.choose(CREDENTIAL_NAMES)?;
        let value = redact::secret(u)?;
        env.push((name.to_owned(), value.clone()));
        // A name drawn twice holds its last value: the run never had the first.
        planted.retain(|(earlier, _)| *earlier != name);
        planted.push((name, value));
    }
    let planted: Vec<String> = planted.into_iter().map(|(_, value)| value).collect();
    run_checked(&argv_of(rest(u)), env, generated.as_ref(), &planted);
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
    if is_plain_session(u.int_in_range(0..=7)?) {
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

/// Whether the count a `serve` input starts with is 0: the input is the
/// client's stdin and nothing else.
fn is_plain_session(count: u32) -> bool {
    count == 0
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
pub fn cli(data: &[u8]) -> Option<i32> {
    run_checked(&argv_of(data), Vec::new(), None, &[])
}

/// `data` as arguments: `\0`-separated, each read lossily.
fn argv_of(data: &[u8]) -> Vec<String> {
    data.split(|b| *b == 0)
        .map(|part| String::from_utf8_lossy(part).into_owned())
        .collect()
}

/// Runs `argv` with the variables `env` adds to the isolation ones, in a
/// folder that holds `workspace` when there is one, and checks the run.
/// An argv that names its own proxy (`--proxy`) is not run, and so is not a
/// pass: the input counts in a random run's tally, and checks nothing (`None`; else the exit code). (A
/// proxy in the workspace's configuration is read by nothing: the setting is
/// retired, `--proxy` is the one way.)
fn run_checked(
    argv: &[String],
    env: Vec<(String, String)>,
    workspace: Option<&crate::generate::workspace::Workspace>,
    planted: &[String],
) -> Option<i32> {
    if names_a_proxy(argv) {
        return None;
    }
    let (code, stdout, stderr) = run_cli_with(argv, env, Folder::Generated(workspace));
    check_run(argv, code, &stdout, &stderr, planted);
    Some(code)
}

/// What a run of `argv` may have done: not crashed (`error[internal]`), exited
/// 0 to 2, printed none of the `planted` secrets and, with `--json`, printed
/// one document.
fn check_run(argv: &[String], code: i32, stdout: &str, stderr: &str, planted: &[String]) {
    assert!(
        !stderr.contains("error[internal]"),
        "{argv:?} crashed: {stderr}"
    );
    assert!(matches!(code, 0..=2), "{argv:?} exited {code}");
    let planted: Vec<&str> = planted.iter().map(String::as_str).collect();
    crate::oracles::no_secret(&planted, stdout);
    crate::oracles::no_secret(&planted, stderr);
    // `--json` prints one document: stdout is exactly one JSON value, with
    // nothing before or after, whatever the exit code, but for the version.
    // (After `--` it is an argument, not the option.)
    if argv
        .iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--json")
        && !answered_the_version(argv, code, stdout)
    {
        json_one_document(argv, code, stdout);
    }
}

/// The version an in-process run reports (`Host::version` in [`run_cli_with`]).
const VERSION: &str = "0.0.0";

/// Whether the run answered the version `argv` asks for: `--version` and `-V`
/// print `opentide <version>` in plain text even with `--json`, and exit 0
/// (`docs/cli/global-options.md`, "Version"), whatever words come after the
/// flag (`-V nosuch --json`): the answer comes before the rest of the line
/// is checked (#3706, #3795).
fn answered_the_version(argv: &[String], code: i32, stdout: &str) -> bool {
    code == 0
        && stdout == format!("opentide {VERSION}\n")
        && argv
            .iter()
            .take_while(|arg| *arg != "--")
            .any(|arg| asks_the_version(arg))
}

/// Whether `word` asks for the version: `--version`, or a bundle of short
/// flags with a `V` in it (`-V`, `-VVV`, `-VV` and then bytes no flag is).
fn asks_the_version(word: &str) -> bool {
    word == "--version" || (word.starts_with('-') && !word.starts_with("--") && word.contains('V'))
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

/// A local port nothing listens on: where every proxy variable of an
/// in-process run points, so a request the command line makes (`doctor`
/// asks PyPI, `setup skills discover` asks GitHub, a tenant call) is a refused
/// connection on this machine and never an answer from outside it.
pub const DEAD_PROXY: &str = "http://127.0.0.1:1";

/// The variables an in-process run holds to stay below its scratch folder
/// and on this machine: no search for a repository goes above the temporary
/// directory (a `setup hooks` line would otherwise find a checkout above
/// `TMPDIR` and install a hook into it), git reads no configuration of the
/// host's, and every request goes through [`DEAD_PROXY`] (`NO_PROXY` empty,
/// so no host is sent direct).
pub fn isolation() -> Vec<(String, String)> {
    let temp = std::env::temp_dir();
    let ceiling = canonical(&temp);
    let mut pairs = vec![
        ("GIT_CEILING_DIRECTORIES".to_owned(), ceiling),
        ("GIT_CONFIG_NOSYSTEM".to_owned(), "1".to_owned()),
        ("GIT_CONFIG_GLOBAL".to_owned(), "/dev/null".to_owned()),
        ("NO_PROXY".to_owned(), String::new()),
        ("no_proxy".to_owned(), String::new()),
    ];
    for name in [
        "HTTP_PROXY",
        "HTTPS_PROXY",
        "ALL_PROXY",
        "http_proxy",
        "https_proxy",
        "all_proxy",
    ] {
        pairs.push((name.to_owned(), DEAD_PROXY.to_owned()));
    }
    pairs
}

/// Whether `argv` names a proxy of its own (`--proxy`): the one option that
/// could point a run outside the machine, so a run with it is not made.
fn names_a_proxy(argv: &[String]) -> bool {
    argv.iter()
        .take_while(|arg| *arg != "--")
        .any(|arg| arg == "--proxy" || arg.starts_with("--proxy="))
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

/// What a run's folder holds.
#[derive(Clone, Copy)]
pub enum Folder<'a> {
    /// Nothing.
    Empty,
    /// The static corpus workspace (`tests/fixtures/tide_corpus/current`).
    Corpus,
    /// A generated workspace, or nothing.
    Generated(Option<&'a crate::generate::workspace::Workspace>),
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
    run_cli_with(
        argv,
        env,
        if workspace {
            Folder::Corpus
        } else {
            Folder::Empty
        },
    )
}

/// [`run_cli_in`] with the folder named by `folder`.
pub fn run_cli_with(
    argv: &[String],
    env: Vec<(String, String)>,
    folder: Folder<'_>,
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
    if let Some(dir) = &scratch {
        match folder {
            Folder::Empty | Folder::Generated(None) => {}
            Folder::Corpus => copy_workspace(dir.path()),
            Folder::Generated(Some(generated)) => generated.write_to(dir.path()),
        }
    }
    let err = Buffer::default();
    let host = opentide_cli::Host {
        version: VERSION.into(),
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
pub fn serve(data: &[u8]) -> usize {
    let lines = serve_session(data);
    for line in &lines {
        check_line(line);
    }
    lines.len()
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
    // `initialize` may install the client's transport for the whole process.
    crate::global::assert_alone();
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

#[cfg(test)]
mod tests {
    use std::net::TcpListener;
    use std::time::Duration;

    use super::*;

    /// Runs `argv` with every proxy variable at a listener of this test, which
    /// closes each connection at once, and returns what the run printed and
    /// how many connections reached it: the run went to the proxy it was
    /// given, nowhere else, and got no answer.
    fn through_a_listener(argv: &[&str], workspace: bool) -> (String, usize) {
        use std::sync::atomic::{AtomicUsize, Ordering};
        // No other test's transport takes the connections.
        let _held = crate::global::hold("cli");
        let listener = TcpListener::bind("127.0.0.1:0").expect("a local port");
        let proxy = format!("http://{}", listener.local_addr().expect("its address"));
        let connections = std::sync::Arc::new(AtomicUsize::new(0));
        let counted = std::sync::Arc::clone(&connections);
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stopping = std::sync::Arc::clone(&stop);
        listener.set_nonblocking(true).expect("non-blocking");
        let acceptor = std::thread::spawn(move || {
            while !stopping.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        counted.fetch_add(1, Ordering::SeqCst);
                        drop(stream);
                    }
                    Err(_) => std::thread::yield_now(),
                }
            }
        });
        let env = [
            "HTTP_PROXY",
            "HTTPS_PROXY",
            "ALL_PROXY",
            "http_proxy",
            "https_proxy",
            "all_proxy",
        ]
        .into_iter()
        .map(|name| (name.to_owned(), proxy.clone()))
        .collect();
        let argv: Vec<String> = argv.iter().map(|arg| (*arg).to_owned()).collect();
        let (_, stdout, _) = run_cli_in(&argv, env, workspace);
        stop.store(true, Ordering::SeqCst);
        let _joined = acceptor.join();
        (stdout, connections.load(Ordering::SeqCst))
    }

    #[test]
    fn isolation_points_every_proxy_at_a_refused_port_and_no_host_goes_direct() {
        let pairs = isolation();
        let value = |name: &str| {
            pairs
                .iter()
                .find(|(key, _)| key == name)
                .map(|(_, value)| value.as_str())
        };
        for name in [
            "HTTP_PROXY",
            "HTTPS_PROXY",
            "ALL_PROXY",
            "http_proxy",
            "https_proxy",
            "all_proxy",
        ] {
            assert_eq!(value(name), Some(DEAD_PROXY), "{name}");
        }
        assert_eq!(value("NO_PROXY"), Some(""));
        assert_eq!(value("no_proxy"), Some(""));
        // Nothing listens there.
        assert!(
            std::net::TcpStream::connect_timeout(
                &"127.0.0.1:1".parse().expect("an address"),
                Duration::from_millis(500)
            )
            .is_err()
        );
    }

    /// The folder of a run holds the generated workspace: `lint` finds the
    /// objects in it, and a workspace seed has the bit and the length that
    /// draw one.
    #[test]
    fn a_run_in_a_generated_workspace_lints_its_objects() {
        let bytes = crate::generate::workspace::spread(5);
        let mut u = Unstructured::new(&bytes[..200]);
        let generated =
            crate::generate::workspace::workspace(&mut crate::generate::Draw::new(&mut u));
        assert!(!generated.entries.is_empty(), "the spread draws objects");
        let (code, stdout, _) = run_cli_with(
            &["--json".to_owned(), "lint".to_owned()],
            Vec::new(),
            Folder::Generated(Some(&generated)),
        );
        assert!(matches!(code, 0 | 1), "{code}: {stdout}");
        let document: serde_json::Value = serde_json::from_str(&stdout).expect("one document");
        let seen = document.to_string();
        assert!(seen.contains("objects/"), "no object file in {seen}");
    }

    #[test]
    fn the_workspace_seeds_set_the_bit_and_the_length() {
        let dir = crate::saved::crate_dir().join("seeds/cli");
        let mut seen = 0;
        for file in crate::saved::files(&dir) {
            let name = file
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned();
            let bytes = std::fs::read(&file).unwrap_or_default();
            if name.starts_with("workspace-") {
                assert_eq!(bytes.first(), Some(&1), "{name}");
                assert!(usize::from(bytes[1]) + 4 <= bytes.len(), "{name}");
                // The workspace it draws holds objects.
                let drawn = &bytes[2..2 + usize::from(bytes[1])];
                let generated = crate::generate::workspace::workspace(
                    &mut crate::generate::Draw::new(&mut Unstructured::new(drawn)),
                );
                assert!(
                    generated.entries.iter().any(|entry| entry.kind.is_some()),
                    "{name}: its workspace holds no object"
                );
                seen += 1;
            } else {
                assert_eq!(
                    bytes.first().map(|b| b & 1),
                    Some(0),
                    "{name}: format 3 reads a length after the bit"
                );
            }
        }
        assert!(seen >= 4, "{seen} workspace seeds");
    }

    #[test]
    fn a_run_that_names_its_own_proxy_is_not_made() {
        assert!(names_a_proxy(&[
            "--proxy".into(),
            "http://example.org".into()
        ]));
        assert!(names_a_proxy(&[
            "doctor".into(),
            "--proxy=http://example.org".into()
        ]));
        assert!(!names_a_proxy(&["--".into(), "--proxy".into()]));
        assert!(!names_a_proxy(&["doctor".into()]));
    }

    /// `doctor` asks PyPI, and `setup skills discover` asks GitHub: both
    /// through the proxy variables, so both end on this machine.
    #[test]
    fn the_commands_that_ask_the_network_go_to_the_proxy_they_are_given() {
        let (stdout, connections) = through_a_listener(&["--json", "doctor"], false);
        assert!(connections > 0, "doctor never reached the proxy: {stdout}");
        assert!(
            !stdout.contains("is available;") || stdout.contains("0.0.0"),
            "{stdout}"
        );
        let (stdout, connections) =
            through_a_listener(&["--json", "setup", "skills", "discover"], false);
        assert!(
            connections > 0,
            "discover never reached the proxy: {stdout}"
        );
        assert!(
            !stdout.contains("\"manifest_source\":\"remote\""),
            "{stdout}"
        );
    }

    /// A target that reads the whole input leaves nothing of it: one that
    /// returns before the draws, and runs nothing, leaves all of it.
    #[test]
    fn the_cli_and_serve_targets_read_the_whole_input() {
        for (name, target) in [
            (
                "cli",
                cli_target as fn(&mut Unstructured<'_>) -> arbitrary::Result<()>,
            ),
            ("serve", serve_target),
        ] {
            for first in [0_u8, 1, 3, 7, 200] {
                let bytes = [first, 0, 0, 0, 0, b'v', b'e', b'r', b's', b'i', b'o', b'n'];
                let mut u = Unstructured::new(&bytes);
                let _held = crate::global::hold(name);
                assert!(target(&mut u).is_ok(), "{name} {first}");
                assert_eq!(u.len(), 0, "{name} {first} left bytes of the input");
            }
        }
    }

    #[test]
    fn the_arguments_of_a_line_are_its_nul_separated_fields_read_lossily() {
        assert_eq!(argv_of(b""), [""]);
        assert_eq!(argv_of(b"a\0b\0"), ["a", "b", ""]);
        assert_eq!(argv_of(b"\xffx"), ["\u{fffd}x"]);
    }

    #[test]
    fn a_run_returns_its_code_and_what_it_printed() {
        let (code, stdout, _) = run_cli(&["--version".to_owned()]);
        assert_eq!(code, 0);
        assert!(stdout.starts_with("opentide"), "{stdout}");
        let (code, _, stderr) = run_cli(&["no-such-command".to_owned()]);
        assert_eq!(code, 2);
        assert!(stderr.contains("no-such-command"), "{stderr}");
    }

    #[test]
    fn a_checked_run_is_held_to_what_it_may_print() {
        // A secret in a variable the command line echoes would fail the check.
        let secret = "planted-Abcdef12345".to_owned();
        let run = std::panic::catch_unwind(|| {
            run_checked(
                &["--version".to_owned()],
                vec![("MY_API_KEY".to_owned(), secret.clone())],
                None,
                std::slice::from_ref(&secret),
            );
        });
        assert!(run.is_ok(), "a run that prints no secret passes");
        // And it checks: a crash report in stderr, an exit past 2 and a
        // `--json` run whose stdout is not one document each fail.
        let json = std::panic::catch_unwind(|| {
            json_one_document(&["--json".to_owned()], 0, "{} {}");
        });
        assert!(json.is_err(), "two documents are not one");
        json_one_document(&["--json".to_owned()], 0, " {\"a\": 1}\n");
    }

    #[test]
    fn a_run_names_its_proxy_only_before_the_end_of_options() {
        assert!(!names_a_proxy(&["--proxyx".into()]));
        assert!(names_a_proxy(&["a".into(), "--proxy".into()]));
        assert!(!names_a_proxy(&[
            "a".into(),
            "--".into(),
            "--proxy=x".into()
        ]));
    }

    #[test]
    fn a_canonical_path_is_the_paths_real_name() {
        let temp = std::env::temp_dir();
        let shown = canonical(&temp);
        assert!(!shown.is_empty());
        assert_eq!(
            std::path::Path::new(&shown),
            std::fs::canonicalize(&temp)
                .expect("the temporary directory")
                .as_path()
        );
        assert_eq!(
            canonical(std::path::Path::new("/no/such/dir")),
            "/no/such/dir"
        );
    }

    #[test]
    fn a_served_session_answers_each_request_and_every_answer_is_checked() {
        let held = crate::global::hold("serve");
        let lines = serve_session(b"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}\n");
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(lines[0].starts_with("{\"jsonrpc\":\"2.0\","), "{lines:?}");
        assert!(lines[0].contains("\"id\":1"), "{lines:?}");
        assert_eq!(
            serve(b"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}\n"),
            1
        );
        assert_eq!(serve(b""), 0);
        drop(held);
        // A line that is not a message, or is an internal error, fails.
        for bad in [
            "{\"a\":1}",
            "{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32603}}",
            "{\"jsonrpc\":\"2.0\",\"a\":1}\n",
        ] {
            assert!(
                std::panic::catch_unwind(|| check_line(bad)).is_err(),
                "{bad}"
            );
        }
        check_line("{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{}}");
    }

    #[test]
    fn a_run_that_runs_nothing_plans_by_its_first_word_and_answers_ok() {
        use opentide_cli::serve::Runner;
        let request = |argv: &[&str]| opentide_cli::serve::RunRequest {
            argv: argv.iter().map(|word| (*word).to_owned()).collect(),
            cwd: None,
            env: None,
        };
        let plan = NoRuns.plan(&request(&["lint", "--json"]));
        assert_eq!(plan.words, ["lint"]);
        assert_eq!(plan.refused, None);
        // A word the server refuses is refused, with the words it was asked.
        let plan = NoRuns.plan(&request(&["serve"]));
        assert_eq!(plan.words, ["serve"]);
        assert!(plan.refused.is_some(), "{:?}", plan.refused);
    }

    #[test]
    fn a_serve_input_with_a_count_of_zero_is_the_clients_stdin_and_nothing_else() {
        assert!(is_plain_session(0));
        assert!((1..=7).all(|count| !is_plain_session(count)));
    }

    #[test]
    fn the_command_line_target_answers_with_the_exit_code_of_the_run_it_made() {
        assert_eq!(cli(b"--version"), Some(0));
        assert_eq!(cli(b"no-such-command"), Some(2));
        // A line that names a proxy is not run.
        assert_eq!(cli(b"--proxy\0http://example.org\0doctor"), None);
        assert_eq!(cli(b"--proxy=http://example.org"), None);
    }

    #[test]
    fn a_run_is_held_to_no_crash_a_code_below_three_no_secret_and_one_json_document() {
        let args =
            |words: &[&str]| -> Vec<String> { words.iter().map(|w| (*w).to_owned()).collect() };
        let planted = vec!["planted-Abcdef12345".to_owned()];
        let held = |argv: Vec<String>, code: i32, stdout: &'static str, stderr: &'static str| {
            let planted = planted.clone();
            std::panic::catch_unwind(move || check_run(&argv, code, stdout, stderr, &planted))
                .is_ok()
        };
        assert!(held(args(&["x"]), 0, "out", "err"));
        assert!(held(args(&["x"]), 2, "out", "err"));
        assert!(!held(args(&["x"]), 3, "out", "err"));
        assert!(!held(args(&["x"]), -1, "out", "err"));
        assert!(!held(args(&["x"]), 0, "out", "error[internal]: boom"));
        assert!(!held(args(&["x"]), 0, "planted-Abcdef12345", ""));
        assert!(!held(args(&["x"]), 0, "", "a planted-Abcdef12345 b"));
        // `--json` is one document; after `--` it is an argument.
        assert!(held(args(&["--json", "x"]), 0, "{\"a\": 1}", ""));
        assert!(!held(args(&["--json", "x"]), 0, "not json", ""));
        assert!(!held(args(&["x", "--json"]), 1, "", ""));
        assert!(held(args(&["x", "--", "--json"]), 0, "plain text", ""));
    }

    /// #3706, #3795: `-V` (or `--version`) with `--json` answers the version
    /// in plain text, as documented, even on a line clap refuses after the
    /// flag; the one-document check held it to JSON. That line is the one
    /// plain answer a `--json` run may give, and only where it was asked
    /// for, exited 0 and is the whole of stdout.
    #[test]
    fn a_json_run_that_asks_the_version_may_answer_it_in_plain_text() {
        let args =
            |words: &[&str]| -> Vec<String> { words.iter().map(|w| (*w).to_owned()).collect() };
        let held = |argv: Vec<String>, code: i32, stdout: &'static str| {
            std::panic::catch_unwind(move || check_run(&argv, code, stdout, "", &[])).is_ok()
        };
        let line = "opentide 0.0.0\n";
        // Lines shaped like the two saved inputs, as the run answers them.
        for argv in [
            args(&["-V", "", "", "--json", "", ""]),
            args(&["-V", "", "\u{fffd}\u{15}", "", "--json", "l"]),
        ] {
            let (code, stdout, _) = run_cli(&argv);
            assert_eq!((code, stdout.as_str()), (0, line), "{argv:?}");
            assert!(held(argv, code, line));
        }
        assert!(held(args(&["--json", "--version"]), 0, line));
        assert!(held(args(&["-VVV\u{fffd}X", "--json"]), 0, line));
        assert!(held(args(&["-xV", "--json"]), 0, line));
        // Not asked for: no flag, a long option that is not `--version`, a
        // word without the dash, the flag after `--`.
        assert!(!held(args(&["--json", "x"]), 0, line));
        assert!(!held(args(&["--json", "--V"]), 0, line));
        assert!(!held(args(&["--json", "--Version"]), 0, line));
        assert!(!held(args(&["--json", "V"]), 0, line));
        assert!(!held(args(&["--json", "x", "--", "-V"]), 0, line));
        // Asked for, but not the answer: another exit code, another
        // version, more after the line, nothing.
        assert!(!held(args(&["--json", "-V"]), 2, line));
        assert!(!held(args(&["--json", "-V"]), 0, "opentide 1.0.0\n"));
        assert!(!held(args(&["--json", "-V"]), 0, "opentide 0.0.0\nmore\n"));
        assert!(!held(args(&["--json", "-V"]), 0, "opentide 0.0.0"));
        assert!(!held(args(&["--json", "-V"]), 0, ""));
        // A document still passes.
        assert!(held(args(&["--json", "-V"]), 0, "{\"a\": 1}"));
    }

    #[test]
    fn the_corpus_workspace_is_copied_with_its_folders() {
        let dir = tempfile::tempdir().expect("a folder");
        copy_workspace(dir.path());
        let mut files = 0;
        let mut deepest = 0;
        let mut stack = vec![(dir.path().to_path_buf(), 0)];
        while let Some((path, depth)) = stack.pop() {
            for entry in std::fs::read_dir(&path).expect("a folder").flatten() {
                if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                    stack.push((entry.path(), depth + 1));
                } else {
                    files += 1;
                    deepest = deepest.max(depth);
                }
            }
        }
        assert!(files >= 10, "{files} files copied");
        assert!(deepest >= 1, "no file in a folder of its own");
        // The copy is where it was asked to go, even when that is made on the way.
        let nested = dir.path().join("a").join("b");
        copy_workspace(&nested);
        assert!(nested.is_dir());
    }
}
