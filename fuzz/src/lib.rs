//! What each fuzz target does with its input (#182). The same function runs
//! the saved crashes in `fuzz/regressions/` on stable Rust
//! (`crates/opentide-analysis/tests/fuzz_regressions.rs` keeps a copy of
//! the loop), so a fixed crash stays fixed without nightly.

use opentide_analysis::{AnalyzeRequest, LanguageId, MemoryWorkspace};

/// Everything an editor asks of a document: analysis, hover, completion and
/// signature help at a few offsets, and for Tide its index, outline, links,
/// lens and inlay hints. A panic or a run past the fuzzer's `-timeout` is
/// the failure, and so is a parse whose events took a repair
/// (`opentide_parse::repairs`): a grammar's bug, which `build` survives,
/// and so is a scalar map or an assembled injection that took one
/// (`opentide_analysis::tide::repairs`): a decoder's bug.
pub fn exercise(language: LanguageId, text: &str) {
    let path = match language {
        LanguageId::TideYaml => "/w/objects/rules/fuzz.yaml",
        _ => "/w/fuzz.query",
    };
    let host = MemoryWorkspace {
        files: vec![(path.to_string(), text.to_string())],
    };
    let repairs = opentide_parse::repairs();
    let mended = opentide_analysis::tide::repairs();
    let response = opentide_analysis::analyze(
        &host,
        AnalyzeRequest {
            uri: path.to_string(),
            language,
            text: text.to_string(),
        },
    );
    // Every range the client gets must lie in the text.
    let lines = text.split('\n').count() as u32;
    for d in &response.diagnostics {
        assert!(d.range.start.line < lines.max(1), "{d:?}");
    }
    for offset in [0, text.len() / 3, text.len() / 2, text.len()] {
        let offset = text.floor_char_boundary(offset);
        let _ = opentide_analysis::hover(&host, language, text, offset);
        let _ = opentide_analysis::completions(&host, language, text, offset);
        let _ = opentide_analysis::signature_help(&host, language, text, offset);
    }
    if language == LanguageId::TideYaml {
        let index: Vec<_> = opentide_analysis::tide::index_object(path, text).into_iter().collect();
        let _ = opentide_analysis::tide::outline(text);
        let _ = opentide_analysis::tide::document_links(text, &index);
        let _ = opentide_analysis::tide::reference_lens(text, &index);
        let _ = opentide_analysis::tide::inlay_hints(text, &index);
    }
    assert_eq!(opentide_parse::repairs(), repairs, "{language:?}: a parse took a repair");
    assert_eq!(
        opentide_analysis::tide::repairs(),
        mended,
        "{language:?}: a scalar map took a repair"
    );
}

/// Run a session of LSP messages against the host: each `\0`-separated
/// chunk of `data` is one message body, framed with its length, after an
/// `initialize` and before `shutdown` and `exit`. A handler that panics is
/// a failure even though the host would answer `-32603`: the fuzzer's panic
/// hook aborts first.
pub fn session(data: &[u8]) {
    let mut input = Vec::new();
    let mut frame = |body: &[u8]| {
        input.extend(format!("Content-Length: {}\r\n\r\n", body.len()).as_bytes());
        input.extend(body);
    };
    frame(br#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"capabilities":{}}}"#);
    frame(br#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#);
    for body in data.split(|b| *b == 0) {
        if !body.is_empty() {
            frame(body);
        }
    }
    frame(br#"{"jsonrpc":"2.0","id":999999,"method":"shutdown"}"#);
    frame(br#"{"jsonrpc":"2.0","method":"exit"}"#);
    let mut output = Vec::new();
    let _ = opentide_lsp::serve(std::io::Cursor::new(input), &mut output);
}

/// The bytes a client sends, unframed: `data` is the whole input stream of
/// a session, headers included. `session` frames every body correctly; this
/// one reaches the header reader (`Content-Length`, `Content-Type`, line
/// endings, short and oversized bodies). A panic, or a read that does not
/// end, is the failure; an error return (a broken header ends the session)
/// is not.
pub fn framing(data: &[u8]) {
    let _ = opentide_lsp::serve(std::io::Cursor::new(data), std::io::sink());
}

/// The configuration files the schemas in `crates/testdata/config/schemas`
/// name (their router), one of which each input is.
pub const CONFIGURATION_FILES: &[&str] = &[
    "paths.toml",
    "global.toml",
    "deployment.toml",
    "schema.toml",
    "visibility.toml",
    "documentation.toml",
    "sharing.toml",
    "platforms/sentinel.toml",
    "platforms/splunk.toml",
    "platforms/carbon_black_cloud.toml",
    "platforms/sentinel_one.toml",
    "platforms/microsoft_defender.toml",
    "platforms/crowdstrike.toml",
    "platforms/harfanglab.toml",
    "platforms/elastic.toml",
    "platforms/other.toml",
];

macro_rules! schema {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!("../../crates/testdata/config/schemas/", $name)),
        )
    };
}

/// opentide's configuration schemas, as the language server builds them
/// ([`opentide_analysis::ConfigurationSchemas`]): the copies the engine's
/// tests use.
const SCHEMAS: &[(&str, &str)] = &[
    schema!("deployment.schema.json"),
    schema!("documentation.schema.json"),
    schema!("paths.schema.json"),
    schema!("platforms.carbon_black_cloud.schema.json"),
    schema!("platforms.crowdstrike.schema.json"),
    schema!("platforms.microsoft_defender.schema.json"),
    schema!("platforms.elastic.schema.json"),
    schema!("platforms.harfanglab.schema.json"),
    schema!("platforms.schema.json"),
    schema!("platforms.sentinel.schema.json"),
    schema!("platforms.sentinel_one.schema.json"),
    schema!("platforms.splunk.schema.json"),
    schema!("schema.schema.json"),
    schema!("sharing.schema.json"),
    schema!("visibility.schema.json"),
];

const ROUTER: &str = include_str!("../../crates/testdata/config/schemas/configurations.router.json");

/// The schemas, read once per process: hover and completion walk them.
pub fn schemas() -> &'static opentide_analysis::ConfigurationSchemas {
    static SCHEMAS_READ: std::sync::OnceLock<opentide_analysis::ConfigurationSchemas> =
        std::sync::OnceLock::new();
    SCHEMAS_READ.get_or_init(|| {
        let schemas: Vec<(String, String)> = SCHEMAS
            .iter()
            .map(|(name, text)| (name.to_string(), text.to_string()))
            .collect();
        match opentide_analysis::ConfigurationSchemas::parse(ROUTER, &schemas) {
            Ok(schemas) => schemas,
            Err(err) => panic!("the test schemas do not parse: {err}"),
        }
    })
}

/// Configuration TOML as the engine sees it in an editor
/// (`opentide_analysis::config`): the host's checks report findings by
/// `field_path`, and the engine places each in the buffer; hover and
/// completion walk the schemas.
///
/// The input is `<file byte><text>\0<field path>\0<field path>…`: the first
/// byte picks the file from [`CONFIGURATION_FILES`], the text is the buffer,
/// and each field path (`.`-separated, list items by index) is a finding to
/// place, with a severity from its length. A path `!` is skipped (it made a
/// host's checker fail, before the checks were native).
pub fn configuration(data: &[u8]) {
    use opentide_analysis::{ConfigIssue, Severity};

    let Some((&pick, rest)) = data.split_first() else {
        return;
    };
    let mut parts = rest.split(|b| *b == 0);
    let Some(Ok(text)) = parts.next().map(std::str::from_utf8) else {
        return;
    };
    let mut issues = Vec::new();
    for part in parts {
        let Ok(path) = std::str::from_utf8(part) else {
            continue;
        };
        // `!` made a host's checker fail; the checks are native now and
        // cannot (UC-2.6): the saved inputs that hold it place nothing for it.
        if path == "!" {
            continue;
        }
        let severity = match path.len() % 4 {
            0 => Severity::Error,
            1 => Severity::Warning,
            2 => Severity::Information,
            _ => Severity::Hint,
        };
        issues.push(ConfigIssue {
            code: "fuzz_finding".to_string(),
            field_path: if path.is_empty() {
                Vec::new()
            } else {
                path.split('.').map(str::to_string).collect()
            },
            severity,
            message: path.to_string(),
        });
    }
    let schemas = schemas();
    let file = CONFIGURATION_FILES[usize::from(pick) % CONFIGURATION_FILES.len()];
    let path = format!("/w/{}{file}", opentide_analysis::CONFIGURATIONS_DIRECTORY);
    let diagnostics = opentide_analysis::place_configuration_issues(text, issues);
    let lines = text.split('\n').count() as u32;
    for d in &diagnostics {
        assert!(d.range.start.line < lines.max(1), "{d:?}");
        assert!(d.range.end.line < lines.max(1), "{d:?}");
        assert!(
            (d.range.start.line, d.range.start.character)
                <= (d.range.end.line, d.range.end.character),
            "{d:?}"
        );
    }
    for offset in [0, text.len() / 3, text.len() / 2, text.len()] {
        let offset = text.floor_char_boundary(offset);
        let _ = opentide_analysis::configuration_hover(schemas, &path, text, offset);
        let _ = opentide_analysis::configuration_completions(schemas, &path, text, offset);
    }
}

/// The `opentide` command line (UC-3.3, #825): `\0`-separated arguments
/// through the whole clap tree, hoisting, the output modes and the usage
/// errors. The run catches its own panics and reports them as a crash
/// (`error[internal]`), so that report is the failure here. Nothing reaches
/// the filesystem but `--repo`'s existence check: no workspace, no home.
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

/// The folder the fuzzed command lines run in: a line such as `generate docs`
/// writes files where it runs, and never in the source tree (#931).
fn cli_scratch() -> std::path::PathBuf {
    static SCRATCH: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();
    SCRATCH
        .get_or_init(|| {
            let dir =
                std::env::temp_dir().join(format!("opentide-fuzz-cli-{}", std::process::id()));
            let _ = std::fs::create_dir_all(&dir);
            dir
        })
        .clone()
}

/// Runs `opentide` in-process on `argv` in [`cli_scratch`]: exit code,
/// stdout, stderr.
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
    let err = Buffer::default();
    let host = opentide_cli::Host {
        version: "0.0.0".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: Arc::new(Mutex::new(err.clone())),
        cwd: Some(cli_scratch()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let env = opentide_cli::env::Env::default();
    let mut out = Vec::new();
    let code = opentide_cli::run(argv, &env, &host, &mut out, &mut err.clone());
    let stderr = err.0.lock().map(|b| String::from_utf8_lossy(&b).into_owned()).unwrap_or_default();
    (code, String::from_utf8_lossy(&out).into_owned(), stderr)
}

/// A Tide object from arbitrary bytes (`from_node`, UC-1.2): read them as the
/// oracle reads an object file, convert the tree into every model (the
/// samples, and the object models of UC-1.3: both rule revisions with their
/// platform blocks (UC-1.4), the threat vector and the detection objective), and check what comes out. An error's span lies in the document; a value that
/// converts is written back ([`opentide_schema::node::to_yaml`]) and reads
/// back equal. `crates/opentide-schema/tests/fuzz_regressions.rs` keeps a
/// copy of this function for the saved inputs.
pub fn from_node(data: &[u8]) {
    use opentide_schema::node;
    use opentide_schema::objects::{ObjectiveV1_0, RuleV1_0, RuleV1_1, ThreatVectorV1_0};
    use opentide_schema::sample::{SampleV1_0, SampleV1_1};
    let Ok(document) = node::load_bytes(data) else {
        return;
    };
    convert::<SampleV1_0>(&document);
    convert::<SampleV1_1>(&document);
    convert::<RuleV1_0>(&document);
    convert::<RuleV1_1>(&document);
    convert::<ThreatVectorV1_0>(&document);
    convert::<ObjectiveV1_0>(&document);
}

fn convert<T>(document: &opentide_schema::node::Document)
where
    T: opentide_schema::FromNode + serde::Serialize + PartialEq + std::fmt::Debug,
{
    use opentide_schema::from_node::from_document;
    use opentide_schema::node;
    match from_document::<T>(document) {
        Ok(value) => {
            let yaml = node::to_yaml(&value).expect("a converted model writes");
            let again = node::load(&yaml).expect("what to_yaml writes reads back");
            let back: T = from_document(&again).expect("what to_yaml writes converts");
            assert_eq!(back, value, "{yaml}");
        }
        Err(errors) => {
            assert!(!errors.is_empty());
            // An upper bound on the CLI's lines (`\r\n` counts twice here).
            let lines = document.source().split(['\r', '\n']).count();
            for error in &errors {
                assert!(!error.message.is_empty(), "{error:?}");
                if let Some(span) = &error.span {
                    assert!(span.line >= 1 && span.line <= lines + 1, "{error:?}");
                    assert!(span.column >= 1 && span.end_column >= span.column, "{error:?}");
                }
            }
        }
    }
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

/// The largest input [`semantic`] reads: a rule file of a few kilobytes is
/// what an author writes, and a bigger one only slows each run.
pub const SEMANTIC_MAX_INPUT: usize = 16 * 1024;

/// The rule file [`semantic`] writes its input to.
pub const SEMANTIC_RULE: &str = "/ws/objects/rules/fuzz.yaml";

/// The built-in platforms (`opentide_schema::platforms::PLATFORMS`), each
/// enabled without a tenant in the template workspace: the dry run compiles
/// every block a rule has for them.
pub fn semantic_platforms() -> impl Iterator<Item = &'static str> {
    opentide_schema::platforms::PLATFORMS
        .iter()
        .map(|platform| platform.id)
}

/// The template workspace in memory, `rule` its one rule file.
pub fn semantic_workspace(rule: &[u8]) -> Option<opentide_workspace::Workspace> {
    use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
    use std::path::PathBuf;
    use std::sync::Arc;
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    for platform in semantic_platforms() {
        fs.write(
            format!("/ws/.opentide/configurations/platforms/{platform}.toml"),
            "[platform]\nenabled = true\n",
        );
    }
    fs.write(SEMANTIC_RULE, rule);
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .ok()
}

/// What [`semantic_run`] found: the workspace's validation and the dry run.
pub struct SemanticRun {
    /// `opentide validate`: every default check, the compile and the queries.
    pub validation: opentide_workspace::validate::Validation,
    /// `opentide deploy --dry-run --all --strategy PREVIEW,RELEASE`.
    pub dry_run: opentide_compile::dry_run::Outcome,
}

/// Runs `opentide validate` (the default checks, with the compile check and
/// the query engines, as the command line does) and the dry run of every
/// rule for both run strategies, over the template workspace whose rule file
/// is `data`; `None` for an input over [`SEMANTIC_MAX_INPUT`] or a
/// workspace that does not open.
pub fn semantic_run(data: &[u8]) -> Option<SemanticRun> {
    use opentide_compile::dry_run::{self, Request};
    use opentide_compile::plan::Scope;
    use opentide_compile::validate::Compilers;
    use opentide_schema::vocab::Vocabularies;
    use opentide_workspace::validate::Options as ValidateOptions;
    use std::path::PathBuf;

    static VOCABULARIES: std::sync::OnceLock<Vocabularies> = std::sync::OnceLock::new();
    if data.len() > SEMANTIC_MAX_INPUT {
        return None;
    }
    // The values the dry run copies out of a rule (#1927).
    if let Ok(document) = opentide_schema::node::load_bytes(data)
        && let Some(root) = document.root_node()
    {
        let _ = opentide_core::json::Json::from_node(root).to_compact();
    }
    let workspace = semantic_workspace(data)?;
    let validation = workspace.validate(&ValidateOptions {
        query_check: Some(&opentide_analysis::queries::EngineQueries),
        compile_check: Some(&Compilers),
        ..ValidateOptions::default()
    });
    // The template's configuration is fixed, not fuzzed: a failure to read it
    // is the harness's bug, so it panics rather than skip every input.
    let owned = opentide_compile::Owned::new(
        VOCABULARIES.get_or_init(Vocabularies::bundled),
        &workspace.configuration().resolved,
    )
    .expect("the template workspace's configuration reads");
    let request = Request {
        strategies: vec!["PREVIEW".to_owned(), "RELEASE".to_owned()],
        all: true,
        cwd: PathBuf::from("/ws"),
        ..Request::default()
    };
    let changed =
        |_: &std::path::Path, _: &str| -> Result<(Scope, Option<String>), dry_run::ScopeError> {
            Err("no git here".to_owned().into())
        };
    // Every variable a tenant names is set: nothing stops before the compile.
    let dry_run = dry_run::run(&workspace, &owned, &request, &changed, &|_| true);
    Some(SemanticRun {
        validation,
        dry_run,
    })
}

/// The semantic layer (#1946): a rule file from arbitrary bytes in a template
/// workspace that enables every built-in platform, through `validate` (the
/// models, the platform checks, the compile check, the queries) and the dry
/// run's compile of each platform block, `Json::from_node` on the way. A
/// panic is the failure, and so is a dry run that ends in an exit code the
/// command does not have or a validation issue without a code.
/// `crates/opentide-cli/tests/semantic_fuzz_regressions.rs` keeps a copy of
/// this function for the seeds and the saved inputs.
pub fn semantic(data: &[u8]) {
    let Some(run) = semantic_run(data) else {
        return;
    };
    let outcome = &run.dry_run;
    assert!(
        matches!(outcome.exit_code, 0..=2),
        "exit {}",
        outcome.exit_code
    );
    let _ = opentide_core::json::Json::Object(outcome.payload.clone()).to_compact();
    for issue in &run.validation.report.issues {
        assert!(!issue.code.is_empty(), "{issue:?}");
    }
}
