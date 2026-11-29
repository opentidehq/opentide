//! A language server and `validate` and `lint` runs in one process (#2199):
//! the server installs its workspace's declared datasets for the process,
//! and a run, beside it or after it, neither reads nor replaces them; each
//! run checks with its own workspace's. Its own binary: the server's
//! installation is process-wide.

#![cfg(all(feature = "lsp", feature = "queries"))]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use opentide::lint::LintCheck;
use opentide::{LintOptions, Options, ValidateOptions, Workspace};
use opentide_analysis::Declaration;
use serde_json::{Value, json};

/// What the server's workspace declares.
const SERVER_VISIBILITY: &str = r#"[[logsources]]
name = "Contoso_Audit_CL"
description = "Administrative audit events."
system = "sentinel"
"#;

/// What the workspace `validate` and `lint` check declares: the table the
/// corpus's Sentinel rule reads, not the server's.
const RUN_VISIBILITY: &str = r#"[[logsources]]
name = "SecurityEvent"
description = "Windows security events."
system = "sentinel"
"#;

/// The rule whose query reads `SecurityEvent`.
const SENTINEL_RULE: &str = "rule-0001-sentinel-kql.yaml";

/// The codes the server publishes for its buffer `text`, at `version`.
fn published(session: &mut opentide::lsp::MessageSession, version: i64, text: &str) -> Vec<String> {
    let message = if version == 1 {
        json!({
            "jsonrpc": "2.0", "method": "textDocument/didOpen",
            "params": { "textDocument": {
                "uri": "untitled:q.kql", "languageId": "kql", "version": 1, "text": text,
            } },
        })
    } else {
        json!({
            "jsonrpc": "2.0", "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": "untitled:q.kql", "version": version },
                "contentChanges": [{ "text": text }],
            },
        })
    };
    let replies = session.handle(&message.to_string());
    let publish = replies
        .iter()
        .map(|reply| serde_json::from_str::<Value>(reply).unwrap())
        .find(|reply| reply["method"] == "textDocument/publishDiagnostics")
        .unwrap_or_else(|| panic!("no diagnostics published: {replies:?}"));
    publish["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|d| d["code"].as_str().map(str::to_owned))
        .collect()
}

/// The server's view: its own table is known, `SecurityEvent` is not
/// declared.
fn assert_the_server_s_datasets(codes: &[String], when: &str) {
    assert!(
        !codes.iter().any(|code| code == "kql_unknown_table"),
        "{when}: the server lost its declared table: {codes:?}"
    );
    assert!(
        codes.iter().any(|code| code == "kql_table_not_declared"),
        "{when}: the server took another workspace's declarations: {codes:?}"
    );
}

/// The process's declared datasets: the server's.
fn assert_installed_are_the_server_s(when: &str) {
    let installed = opentide_analysis::declared_datasets();
    assert_eq!(
        installed.status("sentinel", "Contoso_Audit_CL"),
        Declaration::Declared,
        "{when}"
    );
    assert_eq!(
        installed.status("sentinel", "SecurityEvent"),
        Declaration::Undeclared,
        "{when}"
    );
}

const QUERY: &str = "Contoso_Audit_CL\n| union SecurityEvent\n| take 1\n";

#[test]
fn validate_and_lint_beside_a_language_server_leave_its_datasets_alone() {
    let mut session = opentide::lsp::MessageSession::new();
    let initialize = json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {
            "processId": null, "rootUri": null, "capabilities": {},
            "initializationOptions": { "workspace": { "visibility": SERVER_VISIBILITY } },
        },
    });
    assert_eq!(session.handle(&initialize.to_string()).len(), 1);
    assert_the_server_s_datasets(&published(&mut session, 1, QUERY), "before the runs");
    assert_installed_are_the_server_s("before the runs");

    let dir = common::tide_corpus();
    std::fs::write(
        dir.path().join(".opentide/configurations/visibility.toml"),
        RUN_VISIBILITY,
    )
    .unwrap();
    let ws = Workspace::open(dir.path(), &Options::default()).unwrap();

    // The runs on another thread, the server answering meanwhile.
    let (done, finished) = std::sync::mpsc::channel();
    let runs = std::thread::spawn(move || {
        for _ in 0..3 {
            let validation = ws.validate(&ValidateOptions::default());
            assert!(
                validation
                    .summary
                    .queries
                    .is_some_and(|queries| queries > 0)
            );
            let lint = ws.lint(&LintOptions::default().check(LintCheck::Queries));
            assert_ne!(lint.failure_code, Some("engine_unavailable"));
            // The run's own declarations, not the server's.
            assert!(
                !lint.findings.iter().any(|finding| {
                    finding.diagnostic.code == "kql_table_not_declared"
                        && finding.entry.path.ends_with(SENTINEL_RULE)
                }),
                "lint read the server's declared datasets: {:?}",
                lint.findings
            );
        }
        let _ = done.send(());
    });
    let mut version = 1;
    while finished.try_recv().is_err() {
        version += 1;
        assert_the_server_s_datasets(&published(&mut session, version, QUERY), "beside the runs");
        assert_installed_are_the_server_s("beside the runs");
        if runs.is_finished() {
            break;
        }
    }
    runs.join().expect("the runs failed");

    assert_the_server_s_datasets(
        &published(&mut session, version + 1, QUERY),
        "after the runs",
    );
    assert_installed_are_the_server_s("after the runs");
}
