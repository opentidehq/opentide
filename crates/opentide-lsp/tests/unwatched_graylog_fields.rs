//! Graylog fields a workspace declares in `visibility.toml` (#4143): a rule's
//! Graylog query loses its `graylog_schema_field` finding when the file on
//! disk declares the field, from the first batch and as the file changes
//! (the client pulls and watches nothing).
//!
//! The declared datasets are process-wide, so this is its own test binary
//! with one test: no other test runs beside it.

#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;
#[path = "common/session.rs"]
mod session;

use common::{Scratch, file_uri, repo_root};
use session::{Capabilities, Client};
use std::path::Path;

/// A server on `root` whose client pulls and watches nothing.
fn start(root: &Path) -> Client {
    Client::start(root, Capabilities::PULL)
}

/// The `(code, message)` a workspace pull reports for the file at `uri`.
fn workspace_findings(client: &mut Client, uri: &str) -> Vec<(String, String)> {
    client
        .workspace_diagnostics(uri)
        .iter()
        .filter_map(|d| {
            Some((
                d["code"].as_str()?.to_owned(),
                d["message"].as_str()?.to_owned(),
            ))
        })
        .collect()
}

/// A rule whose Graylog query reads `soruce_ip`, one edit from the Graylog
/// Schema's `source_ip`.
fn rule() -> String {
    std::fs::read_to_string(repo_root().join("tests/fixtures/graylog/block-graylog.yaml"))
        .unwrap()
        .replace("\r\n", "\n")
        .replace(
            "query: 'EventID:1 AND image_lc:/.*\\\\mshta\\.exe/'",
            "query: 'soruce_ip:10.0.0.1'",
        )
}

fn declaring(system: &str) -> String {
    format!(
        "[[logsources]]\nname = \"Firewall\"\ndescription = \"d\"\nsystem = \"{system}\"\n\n\
         [logsources.columns]\nsoruce_ip = {{ type = \"keyword\" }}\n"
    )
}

#[test]
fn a_declared_graylog_field_in_visibility_toml_silences_its_near_miss_warning() {
    let scratch = Scratch::new("graylog-declared-fields");
    let root = &scratch.0;
    std::fs::create_dir_all(root.join("objects/rules")).unwrap();
    std::fs::create_dir_all(root.join(".opentide/configurations")).unwrap();
    let visibility = root.join(".opentide/configurations/visibility.toml");
    let file = root.join("objects/rules/g.yaml");
    let text = rule();
    assert!(text.contains("query: 'soruce_ip:10.0.0.1'"), "{text}");
    std::fs::write(&file, &text).unwrap();
    // Declared on disk before the server loads the workspace.
    std::fs::write(&visibility, declaring("graylog")).unwrap();
    let uri = file_uri(&file);
    let near_miss = |findings: &[(String, String)]| {
        findings
            .iter()
            .filter(|(code, _)| code == "graylog_schema_field")
            .map(|(_, message)| message.clone())
            .collect::<Vec<_>>()
    };

    let mut client = start(root);
    let declared = workspace_findings(&mut client, &uri);
    assert_eq!(near_miss(&declared), Vec::<String>::new(), "{declared:?}");

    // The declaration goes (or is of another platform's log source): the
    // query is read again.
    for undeclared in [String::new(), declaring("sentinel")] {
        std::fs::write(&visibility, &undeclared).unwrap();
        let after = workspace_findings(&mut client, &uri);
        assert_eq!(
            near_miss(&after),
            [
                "`soruce_ip` is not a field of the Graylog Schema; did you mean `source_ip`? A field the schema lacks matches nothing unless the messages hold it"
            ],
            "{undeclared:?}: {after:?}"
        );
        std::fs::write(&visibility, declaring("graylog")).unwrap();
        let again = workspace_findings(&mut client, &uri);
        assert_eq!(near_miss(&again), Vec::<String>::new(), "{again:?}");
    }
}
